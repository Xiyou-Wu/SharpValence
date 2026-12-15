# The sharp valence bound for geometric ideal triangulations

**Ke Feng, Aijin Lin and Longxiang Wu**

This repository contains the Lean 4 formalization of the paper *The sharp valence bound for geometric ideal triangulations* (`CFMP-A-R2-revised-en.tex`). The [result index](docs/Results.md) links all 27 numbered statements to their proofs. [中文说明](README.zh-CN.md)

## Abstract

We prove that an ideal triangulation of a compact connected $3$-manifold with nonempty boundary is geometric if all its edges have valence at least seven, and that this bound is sharp. To prove geometric realization, we estimate the turn about each lifted edge and determine its sign by computing signed areas on the boundary. We also give a lower bound for the volume in terms of the six valences in each tetrahedron and derive expansions for lengths and volume which, as the minimum valence tends to infinity, are uniform in the triangulation and the valences. For each $n\ge 2$ we construct minimal triangulations with $3n$ tetrahedra whose valence multisets agree tetrahedron by tetrahedron, show that the volumes take $n+1$ values with strictly decreasing successive differences, and determine the number of homeomorphism types at each volume.

## Main results

**Theorem 1.1.** Let $\mathcal T$ be a finite ideal triangulation of a compact connected $3$-manifold with nonempty boundary. If every edge has valence at least $7$, then $\mathcal T$ admits a geometric realization by compact truncated hyperideal tetrahedra in $\mathbb H^3$. The prescribed face pairings are isometries, and the dihedral angles around each edge sum to $2\pi$. The edge lengths are uniquely determined, even if the manifold is nonorientable.

**Corollary 1.2.** The bound $7$ is sharp even for orientable manifolds with connected boundary and triangulations admitting a strict angle structure. The [counterexample](docs/Example175.md) has 175 tetrahedra and minimum edge valence $6$.

## Entry points

- [`Review/Expected.lean`](Review/Expected.lean#L50) states the main theorem in terms of face pairings and edge lengths.
- [`CFMPA/Main.lean`](CFMPA/Main.lean#L33) proves existence and uniqueness. [`Review/Manifold.lean`](Review/Manifold.lean#L73) derives the theorem from the manifold hypotheses.
- [`Review/Witness175.lean`](Review/Witness175.lean#L16) verifies the counterexample used in [the proof of sharpness](CFMPA/Sharp/Expanded.lean#L13).
- [`CFMPA.lean`](CFMPA.lean) imports the proof library.
- [`Tests/Acceptance.lean`](Tests/Acceptance.lean#L28) checks the proved results against independently stated claims.

## Build

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Tests/Acceptance.lean
```

The project uses Lean 4.28.0 and the Mathlib revision in [`lake-manifest.json`](lake-manifest.json). See the [verification record](evidence/README.md) for the full axiom audit and kernel replay, and [mathematical scope](docs/Scope.md) for the proof conventions.
