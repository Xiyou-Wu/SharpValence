#!/usr/bin/env python3
"""Build and check SharpValence. Python 3.9+ standard library only."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
TESTS = Path("verification/Tests")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern)\b|decide\s+\+native")
AXIOMS = re.compile(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", re.M)


def check(condition, message):
    if not condition:
        raise SystemExit("FAIL: " + message)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def utc():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sources():
    groups = {}
    files = set()
    for name in ("Lean_Code", "Showcase", "Showcase_WithProofs"):
        paths = {Path(name + ".lean"), *Path(name).rglob("*.lean")}
        groups[name] = {str(p.with_suffix("")).replace(os.sep, ".") for p in paths}
        files.update(paths)
    files.update(TESTS.glob("*.lean"))
    for p in files:
        check(not FORBIDDEN.search(p.read_text(encoding="utf-8")), f"prohibited token in {p}")
    return files, groups


def frozen(files):
    tracked = set()
    for line in Path("verification/SOURCE.sha256").read_text().splitlines():
        h, name = line.split("  ", 1)
        p = Path(name)
        check(p.is_file() and digest(p) == h, f"source mismatch: {p}")
        tracked.add(p)
    required = files | {Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json"),
                        TESTS / "declarations.tsv"}
    check(tracked == required, "source list mismatch")
    return digest(Path("verification/SOURCE.sha256"))


def audit(file, output):
    expected = Counter(re.findall(r"^#print axioms (\S+)", file.read_text(encoding="utf-8"), re.M))
    actual = AXIOMS.findall(output)
    check(expected and expected == Counter(n for n, _ in actual), f"axiom response mismatch: {file}")
    for n, ax in actual:
        if ax:
            check(set(map(str.strip, ax.split(","))) <= ALLOWED, f"unexpected axioms: {n} [{ax}]")
    return expected


def validate(logs, groups, full):
    def read(label):
        return (logs / (label + ".log")).read_text(encoding="utf-8")

    records = read("Closure")
    found = re.findall(r"^MODULE (\S+) \d+$", records, re.M)
    expected = set.union(*groups.values())
    check(Counter(found) == Counter(expected), "closure module set mismatch")
    check("closure #[" in records, "missing kernel dependency report")
    accepted = audit(TESTS / "Acceptance.lean", read("Acceptance"))
    definitions = audit(TESTS / "Definitions.lean", read("Definitions"))
    check("FinalTest.original_angle" in definitions, "missing original-angle check")
    summary = {"closure_modules": len(found), "acceptance_queries": sum(accepted.values()),
               "definition_queries": sum(definitions.values())}
    if full:
        counted = Counter()
        for f in sorted(TESTS.glob("Audit*.lean")):
            counted.update(audit(f, read(f.stem)))
        expected = Counter(line.split("\t")[1] for line in (TESTS / "declarations.tsv").read_text(
            encoding="utf-8").splitlines())
        check(counted == expected and max(expected.values()) == 1, "theorem list mismatch")
        summary["public_theorems"] = len(counted)
        for label, modules in [("ReplayLibrary", groups["Lean_Code"]),
                               ("ReplayShowcase", groups["Showcase"] | groups["Showcase_WithProofs"])]:
            replayed = re.findall(r"^replaying (\S+)", read(label), re.M)
            check(Counter(replayed) == Counter(modules), "replay module set mismatch: " + label)
            summary[label] = len(replayed)
    return summary


def tasks(full):
    jobs = [("Acceptance", ["lean", "verification/Tests/Acceptance.lean"]),
            ("Closure", ["lean", "verification/Tests/Closure.lean"]),
            ("Definitions", ["lean", "verification/Tests/Definitions.lean"]),
            ("Entries", ["lean", "verification/Tests/Entries.lean"])]
    if full:
        jobs = [("ReplayLibrary", ["leanchecker", "-v", "Lean_Code"]),
                ("ReplayShowcase", ["leanchecker", "-v", "Showcase", "Showcase_WithProofs"]),
                ("Audit", ["lean", "verification/Tests/Audit.lean"])] + jobs
        jobs += [(f.stem, ["lean", f.as_posix()]) for f in sorted(TESTS.glob("AuditPart*.lean"))]
    return [(label, ["lake", "env", *args]) for label, args in jobs]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="audit all theorems and replay all libraries")
    parser.add_argument("--frozen", action="store_true", help="also enforce verification/SOURCE.sha256")
    parser.add_argument("--jobs", type=int, default=1, help="simultaneous checks after the build")
    parser.add_argument("--evidence", action="store_true", help="only inspect bundled evidence, without Lean")
    args = parser.parse_args()
    check(args.jobs > 0, "jobs must be positive")
    files, groups = sources()
    if args.evidence:
        folder = Path("verification/evidence")
        report = json.loads((folder / "report.json").read_text(encoding="utf-8"))
        check(report["source_manifest_sha256"] == frozen(files), "wrong report for these sources")
        check(report["result"] == "PASS" and report["full"], "incomplete recorded run")
        clean = json.loads((folder / "clean-build.json").read_text(encoding="utf-8"))
        check(clean["source_manifest_sha256"] == report["source_manifest_sha256"], "clean build source mismatch")
        check(clean["command"] == ["lake", "build"] and clean["exit_code"] == 0, "clean build failed")
        check(digest(folder / "clean-build.log") == clean["log_sha256"], "clean build log mismatch")
        check("Build completed successfully" in (folder / "clean-build.log").read_text(encoding="utf-8"),
              "incomplete build log")
        for label, cmd in [("Build", ["lake", "build"]), *tasks(True)]:
            record = report["commands"][label]
            check(record["exit_code"] == 0 and record["command"] == cmd, label + " command mismatch")
            check(digest(folder / (label + ".log")) == record["sha256"], label + " log mismatch")
        check(validate(folder, groups, True) == report["checks"], "reported results mismatch")
        print("PASS: bundled source and evidence match. Lean was not run.")
        return

    folder = Path(".verification") / (utc().replace(":", "") + "-" + str(os.getpid()))
    folder.mkdir(parents=True)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "4")
    report = {"started_utc": utc(), "full": args.full, "commands": {},
              "jobs": args.jobs, "lean_threads": env["LEAN_NUM_THREADS"],
              "source_manifest_sha256": frozen(files) if args.frozen else None}
    for name in ("lean", "lake"):
        report[name] = subprocess.check_output([name, "--version"], env=env, text=True).strip()

    def run(job):
        label, command = job
        out = folder / (label + ".log")
        start = time.monotonic()
        entry = {"command": command, "started_utc": utc()}
        conf = env.copy()
        if label.startswith("AuditPart"):
            conf["LEAN_NUM_THREADS"] = "2"
        print("+", *command, flush=True)
        with out.open("wb") as stream:
            rc = subprocess.run(command, env=conf, stdout=stream, stderr=subprocess.STDOUT).returncode
        entry.update(exit_code=rc, sha256=digest(out), seconds=round(time.monotonic() - start, 2))
        check(rc == 0, f"{label} exited with {rc}, see {out}")
        return label, entry

    print("Logs:", folder, flush=True)
    report["commands"].update([run(("Build", ["lake", "build"]))])
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        report["commands"].update(pool.map(run, tasks(args.full)))
    report["checks"] = validate(folder, groups, args.full)
    if args.frozen:
        check(frozen(files) == report["source_manifest_sha256"], "sources changed during verification")
    report.update(result="PASS", finished_utc=utc())
    (folder / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("PASS:", report["checks"])


if __name__ == "__main__":
    main()
