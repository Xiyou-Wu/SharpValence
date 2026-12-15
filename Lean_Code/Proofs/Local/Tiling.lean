import Lean_Code.Proofs.Local.Facets
import Lean_Code.Proofs.Descent.Actual

/-! R2 §12. Local finiteness without degree or numerical length bounds.
Only finitely many base shapes occur. Each normalized row is bounded
by compactness, so local finiteness follows from wall packing. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Set Filter Topology
variable {I J T : Type} {n : I → V4} {t : J → Tile n} {ha : ∀ j, Ordinary (t j).A}

theorem finite_shapes [Finite T] (A : T → Realization.Gram) (hn : WallNormals n)
    (sep : SeparateTiles t) (h : ∀ j, (t j).A ∈ Set.range A) :
    LocallyFinite (fun j => Set.range ((t j).point hn)) := by
  classical
  let rowfn (B : Realization.Gram) (i : Idx) (y : Piece B) :=
    row B (Realization.normalize B y.val) i
  have hc : IsCompact (⋃ k, ⋃ i, Set.range (rowfn (A k) i)) := by
    refine isCompact_iUnion fun k => isCompact_iUnion fun i => isCompact_range ?_
    have hrow : Continuous (fun x => row (A k) x i) := by unfold row; fun_prop
    exact hrow.comp (Hyperbolic.continuous_normalize _)
  obtain ⟨d,hd⟩ := hc.bddBelow
  let D := |d|
  have hD : 0 ≤ D := abs_nonneg _
  have low : ∀ B ∈ Set.range A, ∀ i, ∀ y : Piece B, -D ≤ rowfn B i y := by
    rintro _ ⟨k,rfl⟩ i y
    exact (neg_abs_le d).trans (hd (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,⟨y,rfl⟩⟩⟩))
  intro x
  let s := {y : H | y.val 0 < x.val 0+1}
  have co : Continuous (fun y : H => y.val 0) := (continuous_apply _).comp continuous_subtype_val
  have hs : s ∈ 𝓝 x := (co.tendsto x).eventually (eventually_lt_nhds (by linarith))
  refine ⟨s,hs,?_⟩
  obtain ⟨S,hS⟩ := hn.time_finite ((x.val 0+1)*(2*D+1))
  let C := {j : J | (Set.range ((t j).point hn) ∩ s).Nonempty}
  have mem (j : C) (i : Idx) : (t j.val).label i ∈ S := by
    obtain ⟨y,⟨z,rfl⟩,hy⟩ := j.property
    apply hS
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hy) (by positivity : 0 ≤ 2*D+1))
    apply wall_time_bound _ (hn.1 _)
    constructor
    · rw [Tile.point,Tile.cut]
      exact low _ (h _) i z
    · rw [lorentz_swap]
      exact (t _).mem hn _ _
  let f : C → Idx → S := fun j i => ⟨_,mem j i⟩
  have fi : Function.Injective f := by
    intro a b he
    exact Subtype.ext (sep.distinct (funext fun i => congrArg Subtype.val (congrFun he i)))
  exact Set.finite_coe_iff.mp (Finite.of_injective f fi)

theorem slots_inj {A B : Realization.Gram} (h : Frame.slots A = Frame.slots B) : A = B := by
  let M (v : Fin 6 → ℝ) := fun i j => Gram.matrix (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j
  have he : A.g = B.g := (matrix_entries A).trans ((congrArg M h).trans (matrix_entries B).symm)
  cases A
  cases B
  congr

theorem slots_base (P : Pairing T) {L : Edge P → ℝ} (h : ∀ e, 1 < Real.cosh (L e))
    (k : T) : ∀ i, Frame.slots (gramOf (edgeMap P) (Real.cosh ∘ L) h k) i =
      Real.cosh (L (read P (k,i))) := by
  intro i
  fin_cases i
  · exact edge_gramOf _ _ _ _ (by decide : (0:Idx) ≠ 1)
  · exact edge_gramOf _ _ _ _ (by decide : (0:Idx) ≠ 2)
  · exact edge_gramOf _ _ _ _ (by decide : (0:Idx) ≠ 3)
  · exact edge_gramOf _ _ _ _ (by decide : (1:Idx) ≠ 2)
  · exact edge_gramOf _ _ _ _ (by decide : (1:Idx) ≠ 3)
  · exact edge_gramOf _ _ _ _ (by decide : (2:Idx) ≠ 3)

theorem tiles [Finite T] [Nonempty J] (P : Pairing T) {L : Edge P → ℝ}
    (h : ∀ e, 1 < Real.cosh (L e))
    (pos : ∀ k, Tilt.Positive (gramOf (edgeMap P) (Real.cosh ∘ L) h k))
    (hn : WallNormals n) (ac : Across t ha) (sep : SeparateTiles t)
    (base : J → T) (reads : ∀ j i, Frame.slots (t j).A i = Real.cosh (L (read P (base j,i)))) :
    Decomposes n hn t := by
  let A := gramOf (edgeMap P) (Real.cosh ∘ L) h
  have eq (j : J) : (t j).A = A (base j) :=
    slots_inj (funext fun i => (reads _ _).trans (slots_base P h _ _).symm)
  apply decomposition hn ac (finite_shapes A hn sep (fun j => ⟨_,(eq j).symm⟩))
  intro j
  rw [eq]
  exact pos _

end CFMPA.Kojima
