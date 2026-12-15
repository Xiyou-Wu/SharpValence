import Lean_Code.Proofs.Cover.Transfer

/-! The two coordinate maps actually carry the respective triangle
unions into one another. Each elementary homeomorphism fixes the old
vertices and maps the new vertex to the barycenter of the cut simplex. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}
variable [Fintype V] {S T : Surface V}
namespace Move
variable (m : Move S T)

theorem low_nonneg {x : V → ℝ} (hx : x ∈ body S) : 0 ≤ m.low x :=
  Finset.le_inf' _ _ (fun i _ => hx.1 i)

theorem low_zero {x : V → ℝ} (hx : x ∈ body S) {i : V} (hi : i ∈ m.A)
    (hz : x i = 0) : m.low x = 0 :=
  le_antisymm ((Finset.inf'_le _ hi).trans_eq hz) (m.low_nonneg hx)

theorem forward_mem {x : V → ℝ} (hx : x ∈ body S) : m.forward x ∈ body T := by
  have hn := m.low_nonneg hx
  refine ⟨fun i => ?_,(m.total _ _).trans hx.2.1,?_⟩
  · rw [forward]
    by_cases h : i ∈ m.A
    · rw [shift_old _ h]
      exact sub_nonneg.mpr (Finset.inf'_le _ h)
    rcases eq_or_ne i m.z with rfl|ne
    · rw [shift_new]
      exact add_nonneg (hx.1 _) (mul_nonneg m.pos.le hn)
    rw [stable _ h ne]
    exact hx.1 _
  obtain ⟨t,ht,hs⟩ := hx.2.2
  by_cases h : (↑m.A : Set V) ⊆ t
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' m.nonempty x
    refine ⟨_,m.creates _ ht h i hi,fun j hj => ?_⟩
    by_cases hz : j = m.z
    · exact Or.inl hz
    refine Or.inr ⟨?_,fun h' => ?_⟩
    · by_cases hm : j ∈ m.A
      · exact h hm
      exact hs _ (fun hh => hj ((m.stable hm hz _ _).trans hh))
    apply hj
    rw [show j = i from h',forward,shift_old _ hi,low,he,sub_self]
  obtain ⟨i,hi,hne⟩ := not_subset.mp h
  have eq := m.low_zero hx (i := i) hi (by_contra fun ne => hne (hs _ ne))
  refine ⟨_,m.unchanged t ht h,?_⟩
  simpa [forward,shift,eq] using hs

theorem back_mem {x : V → ℝ} (hx : x ∈ body T) : m.back x ∈ body S := by
  refine ⟨fun i => ?_,(m.total _ _).trans hx.2.1,?_⟩
  · rcases eq_or_ne i m.z with rfl|ne
    · exact (m.restored _).ge
    rw [back]
    by_cases h : i ∈ m.A
    · rw [shift_old _ h,sub_neg_eq_add]
      exact add_nonneg (hx.1 _) (div_nonneg (hx.1 _) m.pos.le)
    rw [stable _ h ne]
    exact hx.1 _
  obtain ⟨t,ht,hs⟩ := hx.2.2
  obtain ⟨u,hu,hsub,h⟩ := m.erases t ht
  refine ⟨u,hu,fun j hj => ?_⟩
  have ne : j ≠ m.z := fun he => hj (he.symm ▸ m.restored x)
  by_cases hn : x j ≠ 0
  · exact (hsub (hs _ hn)).resolve_left ne
  by_cases hm : j ∈ m.A
  · apply h _ hm
    apply hs
    intro hz
    apply hj
    rw [back,shift_old _ hm,not_not.mp hn,hz,zero_div,neg_zero,sub_zero]
  exact (hj ((m.stable hm ne _ _).trans (not_not.mp hn))).elim

def homeo : ↥(body S) ≃ₜ ↥(body T) where
  toFun x := ⟨_,m.forward_mem x.property⟩
  invFun y := ⟨_,m.back_mem y.property⟩
  left_inv x := Subtype.ext (m.left x.property)
  right_inv y := Subtype.ext (m.right y.property)
  continuous_toFun := (m.cont_forward.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (m.cont_back.comp continuous_subtype_val).subtype_mk _

theorem fixed (x : ↥(body S)) (i : V) (hx : x.val = Pi.single i 1) :
    (m.homeo x).val = x.val := by
  obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne m.card i
  have hz := m.low_zero x.property hj (by rw [hx,Pi.single_eq_of_ne ne])
  change m.forward x.val = x.val
  funext k
  simp [forward,shift,hz]

end Move
end CFMPA.Cover.Stellar
