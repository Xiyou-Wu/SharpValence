import Lean_Code.Proofs.B175.Root
import Lean_Code.Proofs.B175.Simple
import Lean_Code.Proofs.B175.One
import Lean_Code.Proofs.Sharp.Threshold
import Lean_Code.Proofs.Sharp.Manifold

/-! CFMP-B v3, the 175-tetrahedron witness for CFMP-A Corollary 1.2. -/
noncomputable section
namespace CFMPA.B175
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel TopologicalSpace
open CFMPA.Sharp (OrientedManifold ManifoldGuarantees SeparateSix fixed_charts second_countable connected_core connected_boundary strict_of_one_vertex)
open scoped Classical

theorem separate : SeparateSix P := by
  intro t i j hd he
  rw [degree_eq,weight_read] at hd
  exact simple_slot t i j hd (congrArg edgeTag he)

theorem example_manifold : OrientedManifold P := by
  let c := standard_compatible P
  letI : CompactSpace (FixedCore P) := glued_compact c
  have H := fixed_charts oriented separate low
  exact ⟨(orientable_iff_faceSigns P).mp oriented, inferInstance,glued_t2 c,
    second_countable H,connected_core c oneVertex,H,connected_boundary c oneVertex⟩

theorem example_strict : ∃ a, Sharp.Strict P a := strict_of_one_vertex P oneVertex low high

theorem example_bad : ¬ ∃ L, Geometry P L := by
  obtain ⟨K,hK,hf⟩ := flat_solution
  exact Sharp.flat_obstruction P K hK hf

theorem example_nonrealized : ¬ Realized P :=
  fun h => example_bad ((realized_iff_geometry P).mp h)

theorem sharp : IsLeast {n | ManifoldGuarantees n} 7 := by
  constructor
  · intro T _ _ Q hm _ h7
    exact (realized_iff_geometry Q).mpr
      (orientable_exists Q ((orientable_iff_faceSigns Q).mpr hm.1) h7)
  · intro n hn
    by_contra! h
    exact example_nonrealized
      (hn _ P example_manifold example_strict (fun e => le_trans (by omega : n ≤ 6) (low e)))

end CFMPA.B175

#print axioms CFMPA.B175.sharp
