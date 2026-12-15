# Server verification

**PASS** · Linux x86_64 · Lean 4.28.0 · 2026-12-15 UTC

The first build used the proof inputs extracted from a source archive in a fresh directory. It started with no project build directory or project `.olean` files. The server reused the external Lean toolchain and the packages pinned by the [Lake manifest](../lake-manifest.json), including their compiled dependencies. The release contains no external package cache.

The clean build began at 2026-12-15T11:59:18Z and completed at 2026-12-15T12:05:53Z. The full verification ended at 2026-12-15T12:13:54Z. All times are UTC. The [clean build record](clean-build.json) includes the dependency commits and log digest. The [raw log](clean-build.log) retains 52 warning messages. No build error was ignored.

## What was checked

| Check | Result | Output |
|---|---:|---|
| Clean `lake build` | Exit 0 | [Full output](clean-build.log) |
| Theorem interfaces and axiom queries | 130 | [Acceptance](Acceptance.log) |
| Core definitions and original paths | 21 | [Definitions](Definitions.log) |
| Signature inspection | Exit 0 | [Entries](Entries.log) |
| Public CFMPA and Review theorems | 4,614 | [Inventory](../Tests/declarations.tsv) and the 18 audit logs below |
| Transitive axiom check across CFMP7, CFMPA and Review | 1,342 modules | [Closure](Closure.log) |
| CFMP7 kernel replay | 509 modules | [Base](ReplayBase.log) |
| CFMPA and Review kernel replay | 833 modules | [Paper](ReplayPaper.log) |
| Original-path check replay | 1 module | [RawAcceptance](ReplayRaw.log) |

The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The axiom audit compares every requested name with the reported names. The replay check compares the actual module names with the source tree, including the root modules. The extra original-path module is checked separately from the three-library closure.

## Reproduce

From the repository root, run `python3 scripts/verify.py --full --frozen` for an independent run. The server used `LEAN_NUM_THREADS=16` and `--jobs 24` after a clean build with 28 Lean threads. Checks may run sequentially on a smaller machine. The Build entry in the [command record](report.json) is a second build in the already compiled project.

For offline inspection run `python3 scripts/verify.py --evidence`. This checks source and log hashes, axiom reports and replay lists. The supplied records are unsigned. They allow comparison and do not provide independent authentication of a machine or an author. Rebuild the sources for independent confirmation. The mathematical correspondence with the paper is documented in [Results](../docs/Results.md) and [Scope](../docs/Scope.md).

## Command log

| Output | Command | Exit |
|---|---|---:|
| [`Build`](Build.log) | `lake build` | 0 |
| [`ReplayBase`](ReplayBase.log) | `lake env leanchecker -v CFMP7` | 0 |
| [`ReplayPaper`](ReplayPaper.log) | `lake env leanchecker -v CFMPA Review` | 0 |
| [`Audit`](Audit.log) | `lake env lean Tests/Audit.lean` | 0 |
| [`Acceptance`](Acceptance.log) | `lake env lean Tests/Acceptance.lean` | 0 |
| [`Closure`](Closure.log) | `lake env lean Tests/Closure.lean` | 0 |
| [`Definitions`](Definitions.log) | `lake env lean Tests/Definitions.lean` | 0 |
| [`Entries`](Entries.log) | `lake env lean Tests/Entries.lean` | 0 |
| [`ReplayRaw`](ReplayRaw.log) | `lake env leanchecker -v RawAcceptance` | 0 |
| [`AuditPart00`](AuditPart00.log) | `lake env lean Tests/AuditPart00.lean` | 0 |
| [`AuditPart01`](AuditPart01.log) | `lake env lean Tests/AuditPart01.lean` | 0 |
| [`AuditPart02`](AuditPart02.log) | `lake env lean Tests/AuditPart02.lean` | 0 |
| [`AuditPart03`](AuditPart03.log) | `lake env lean Tests/AuditPart03.lean` | 0 |
| [`AuditPart04`](AuditPart04.log) | `lake env lean Tests/AuditPart04.lean` | 0 |
| [`AuditPart05`](AuditPart05.log) | `lake env lean Tests/AuditPart05.lean` | 0 |
| [`AuditPart06`](AuditPart06.log) | `lake env lean Tests/AuditPart06.lean` | 0 |
| [`AuditPart07`](AuditPart07.log) | `lake env lean Tests/AuditPart07.lean` | 0 |
| [`AuditPart08`](AuditPart08.log) | `lake env lean Tests/AuditPart08.lean` | 0 |
| [`AuditPart09`](AuditPart09.log) | `lake env lean Tests/AuditPart09.lean` | 0 |
| [`AuditPart10`](AuditPart10.log) | `lake env lean Tests/AuditPart10.lean` | 0 |
| [`AuditPart11`](AuditPart11.log) | `lake env lean Tests/AuditPart11.lean` | 0 |
| [`AuditPart12`](AuditPart12.log) | `lake env lean Tests/AuditPart12.lean` | 0 |
| [`AuditPart13`](AuditPart13.log) | `lake env lean Tests/AuditPart13.lean` | 0 |
| [`AuditPart14`](AuditPart14.log) | `lake env lean Tests/AuditPart14.lean` | 0 |
| [`AuditPart15`](AuditPart15.log) | `lake env lean Tests/AuditPart15.lean` | 0 |
| [`AuditPart175`](AuditPart175.log) | `lake env lean Tests/AuditPart175.lean` | 0 |
