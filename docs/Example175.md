# The 175-tetrahedron example

The witness used here comes from *Non-geometric ideal triangulations with all edge valences at least six*, CFMP-B v3, Theorem 1.1 and Appendix A. The reference file `CFMP-B-v3-en.pdf` has SHA-256 `634a9d1f1aa9596f3357f560e4f51abda4b94e26b5796d9a3be47ff0e004c6fd`. The paper is distributed separately.

[The independent statement](../Lean_Code/Interfaces/Witness175.lean#L16) supplies a pairing on `Fin 175` for CFMP-A, Corollary 1.2. It proves compactness, connectedness and orientability of the manifold, connectedness of the boundary, existence of a strict angle structure, the edge valences and the impossibility of a measured geometric realization for this pairing.

## From the paper to the pairing

[Paper.lean](../Lean_Code/Proofs/B175/Paper.lean) lists the signs, three lateral entries and optional base triple of each row of Table 1 on page 28. Compare these fields with the PDF to check the transcription. A lateral entry `(m,true)` denotes the starred index m. The five subscript-A entries are the third entries of rows 0, 3, 6, 9 and 12. The six edge-orbit columns are unnecessary for defining face maps. Lean computes the quotient from the actual maps.

| Paper | Lean tetrahedron numbers | Convention |
|---|---|---|
| A fans | 0–9 | 5i + j for i = 0, 1. Sheets 2 and 3 use the reversed fan. |
| B blocks | 10–173 | 10 + 41i + k, with i from 0 to 3 and k from 0 to 40. |
| F | 174 | The old cyclic order is relabelled to put the diagonals at slots 0 and 5. |

To orient all blocks consistently, the local labels 1 and 2 are interchanged on negatively signed blocks. The function `matchesFace` checks the mate and the images of the three ordered vertices after relabelling. The lemmas [fans](../Lean_Code/Proofs/B175/Paper.lean#L120) and [table_one](../Lean_Code/Proofs/B175/Paper.lean#L138) check these prescriptions against the actual pairing `CFMPA.B175.P`. [Data.lean](../Lean_Code/Proofs/B175/Data.lean) separately verifies the inverse maps and orientation of the 700 face occurrences.

## Quotient and boundary

[One.lean](../Lean_Code/Proofs/B175/One.lean) connects all 700 corners by descent along face identifications. [Edges.lean](../Lean_Code/Proofs/B175/Edges.lean) identifies equivalent occurrences and proves a sum formula with multiplicities. [Counts.lean](../Lean_Code/Proofs/B175/Counts.lean) gives a bijection from quotient edges to `Fin 147` and the following degree formula.

| Lean labels | Number of edges | Valence | Local edge occurrences |
|---|---:|---:|---:|
| 0–143 | 144 | 6 | 864 |
| 144 | 1 | 20 | 20 |
| 145–146 | 2 | 83 | 166 |
| Total | 147 | | 1,050 |

The [manifold and angle proofs](../Lean_Code/Proofs/B175/Final.lean#L19) use the actual quotient and strict inequalities at corners. The [acceptance statement](../verification/Tests/Acceptance.lean#L204) checks all hypotheses for a single pairing.

## A flat solution and the optimal bound

Table 2 on page 32 provided a starting vector for a numerical refinement. Only the resulting rational data enter Lean. [Center.lean](../Lean_Code/Proofs/B175/Center.lean) defines the centre by taking inverse hyperbolic cosines of rationals with denominator 10⁴⁰. All estimates are checked over the 147 actual edge coordinates. Rebuilding requires only the Lean sources and the pinned dependencies.

1. [Local angle certificates](../Lean_Code/Proofs/B175/Cert/Table.lean) use integer tests and the [cosine bounds](../Lean_Code/Proofs/Family/Cert/Cosine.lean). [Residual.lean](../Lean_Code/Proofs/B175/Cert/Residual.lean#L10) proves that the sum of absolute edge errors is less than 10⁻¹⁴.
2. In the closed sup-norm box of radius 10⁻⁸, [OneBox.lean](../Lean_Code/Proofs/B175/OneBox.lean) and [Root.lean](../Lean_Code/Proofs/B175/Root.lean#L23) keep every block other than F ordinary. Every edge occurs in at least one such block. [FlatWitness.lean](../Lean_Code/Proofs/B175/FlatWitness.lean) gives a clipped angle of π on F.
3. [Near.lean](../Lean_Code/Proofs/B175/Near.lean) minimizes the energy on the box. A positive outward derivative rules out the boundary. The interior minimizer solves the extended equations.
4. [The flat solution](../Lean_Code/Proofs/B175/Root.lean#L49) exhibits the phenomenon noted in CFMP-A, line 179. [The obstruction](../Lean_Code/Proofs/Sharp/Threshold.lean) applies uniqueness with a hypothetical geometric solution as the ordinary endpoint. The two solutions would coincide, contradicting the angle on F.
5. [The lower bound](../Lean_Code/Proofs/B175/Final.lean#L35) follows because any proposed threshold at most six would force a realization of this pairing. The upper bound follows from Theorem 1.1. [The expanded statement](../Lean_Code/Proofs/Sharp/Expanded.lean#L13) uses the measured realization predicate.

## Reproduce the checks

After `lake build` in the repository root, run

```bash
lake env lean verification/Tests/Acceptance.lean
lake env lean verification/Tests/AuditPart175.lean
```

[Acceptance](../verification/evidence/Acceptance.log) contains the interface and axiom checks under `accepted_175` and `CFMPA.B175`. [AuditPart175](../verification/evidence/AuditPart175.log) contains the public theorem queries specific to this witness and its outward derivative estimate. The [full verification record](../verification/evidence/README.md) includes module replay and the transitive dependency check.
