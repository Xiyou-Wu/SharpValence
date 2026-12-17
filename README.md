# The sharp valence bound for geometric ideal triangulations

[![Lean verification](https://github.com/Xiyou-Wu/SharpValence/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Xiyou-Wu/SharpValence/actions/workflows/lean.yml)

**Ke Feng, Aijin Lin and Longxiang Wu**

This repository contains the Lean 4 formalization of the paper [*The sharp valence bound for geometric ideal triangulations*](https://arxiv.org/pdf/2612.24869). The [result index](docs/Results.md) links all 27 numbered statements to their proofs.

## Main results

Let $\mathcal T$ be an ideal triangulation of a compact connected $3$-manifold $M$ with nonempty boundary. Write $m$ for the minimum edge valence of $\mathcal T$.

**Theorem 1.1.** Suppose that $m \ge 7$. Then $\mathcal T$ is geometric. One can realize its tetrahedra as nondegenerate compact truncated hyperideal tetrahedra in $\mathbb H^3$ so that the prescribed pairings are isometries of the lateral faces and the dihedral angles sum to $2\pi$ at every edge. The resulting edge lengths are uniquely determined, whether or not $M$ is orientable.

**Corollary 1.2.** Even if we restrict to orientable manifolds with connected boundary and triangulations admitting a strict angle structure, $7$ is still the smallest lower bound on all edge valences that guarantees $\mathcal T$ is geometric.

*Proof.* The [175-tetrahedron example](docs/Example175.md) in the companion paper is a nongeometric triangulation of an orientable manifold with connected boundary. It admits a strict angle structure and has edge valences $6$, $20$ and $83$. Thus a lower bound of $6$ does not suffice, while Theorem 1.1 shows that $7$ does. $\square$

## Where to start

| File | Contents |
| --- | --- |
| [`Showcase.lean`](Showcase.lean) | Statements of Theorem 1.1 and Corollary 1.2 in Lean |
| [`Showcase_WithProofs.lean`](Showcase_WithProofs.lean) | Proofs of both statements and their axiom dependencies |
| [`Lean_Code.lean`](Lean_Code.lean) | Imports the complete [proof library](Lean_Code) |
| [`docs/Results.md`](docs/Results.md) | All 27 numbered results, with links to the Lean declarations |

The proof of [Theorem 1.1](Lean_Code/MainTheorem.lean#L33) combines existence on the oriented cover, descent and uniqueness. The [manifold formulation](Lean_Code/Interfaces/Manifold.lean#L73) derives the edge condition used in the showcase. For [Corollary 1.2](Lean_Code/Proofs/Sharp/Expanded.lean#L13), see the [175-tetrahedron witness](Lean_Code/Interfaces/Witness175.lean#L16).

## Build

With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Showcase_WithProofs.lean
```

The project uses Lean 4.28.0 and the Mathlib revision in [`lake-manifest.json`](lake-manifest.json). The last command prints the axioms used by both showcase theorems.

For a full kernel replay and axiom audit, run `python3 verification/verify.py --full --frozen`. The [server verification record](verification/evidence/README.md) includes the clean build log and instructions for checking the archived results. See [mathematical scope](docs/Scope.md) for the source layout and the conventions used in the proofs.
