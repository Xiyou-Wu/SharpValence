import Lean_Code.Foundations.Descent.Marked

/-! A limsup covering criterion. Finite Hausdorff covers are obtained
from the tails of one square summable family, with no countability
hypothesis on the set indexing the boundary planes. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

def chordSq (u v : Space) : ℝ := ∑ j, (u j - v j)^2

theorem unit_bounds {u : Space} (hu : ∑ j, (u j)^2 = 1) (j : Fin 3) :
    |u j| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun i => u i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hu] at h
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem compact_ideal (K : Set H) : IsCompact (ideal K) := by
  have c : Continuous (fun x : Space => ∑ j, x j ^ 2) := by fun_prop
  have h : IsClosed (ideal K) :=
    isClosed_closure.inter (isClosed_eq c continuous_const)
  apply (isCompact_Icc (a := (fun _ : Fin 3 => (-1:ℝ))) (b := fun _ => 1)).of_isClosed_subset h
  intro u hu
  exact ⟨fun i => (abs_le.mp (unit_bounds hu.2 i)).1,fun i => (abs_le.mp (unit_bounds hu.2 i)).2⟩

variable {I : Type} {K : Set H}

theorem null_of_caps (u : I → Space) (r : I → ℝ)
    (unit : ∀ i, ∑ j, (u i j)^2 = 1) (pos : ∀ i, 0 < r i)
    (summ : Summable (fun i => r i ^ 2))
    (cover : ∀ x ∈ ideal K, ∀ δ : ℝ, 0 < δ → ∃ i, r i < δ ∧ chordSq x (u i) < r i ^ 2) :
    NullAtInfinity K := by
  classical
  intro ε hε
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp summ ε hε
  let a := insert ε (s.image r)
  have ha : a.Nonempty := ⟨ε,Finset.mem_insert_self _ _⟩
  let b := a.min' ha
  have hb : 0 < b := by
    rcases Finset.mem_insert.mp (a.min'_mem ha) with h|h
    · exact hε.trans_eq h.symm
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact (pos i).trans_eq hi
  let U (i : I) := {x : Space | r i < b ∧ chordSq x (u i) < r i^2}
  have op (i) : IsOpen (U i) := by
    have hc : Continuous (fun x => chordSq x (u i)) := by unfold chordSq; fun_prop
    exact (isOpen_const).inter (isOpen_lt hc continuous_const)
  obtain ⟨t,ht⟩ := (compact_ideal K).elim_finite_subcover U op (by
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx b hb
    exact Set.mem_iUnion.mpr ⟨i,hi⟩)
  let p := t.filter (fun i => r i < b)
  have dis : Disjoint p s := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    exact (Finset.mem_filter.mp hi).2.not_ge
      (a.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi')))
  let e := Fintype.equivFin p
  refine ⟨Fintype.card p,fun i => u (e.symm i),fun i => r (e.symm i),?_,?_,?_⟩
  · intro i
    exact ⟨pos _,(Finset.mem_filter.mp (e.symm i).property).2.trans_le
      (a.min'_le ε (Finset.mem_insert_self _ _)),unit _⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hit,hxi⟩ := Set.mem_iUnion.mp hi
    refine ⟨e ⟨i,Finset.mem_filter.mpr ⟨hit,hxi.1⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hxi.2
  · rw [e.symm.sum_comp (fun i : p => r i ^ 2)]
    change ∑ i ∈ p.attach, r i.val ^ 2 < ε
    rw [Finset.sum_attach p (fun i => r i ^ 2)]
    exact (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hs p dis)

end
end CFMP7.Descent.Rigidity

