import Lean_Code.Foundations.Descent.WallNull
import Lean_Code.Foundations.Geometry.Normals

/-! R1 §7. Uniform wall distance estimates for marked blocks.
The estimates do not compare deck translates. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization
noncomputable section

def BoundedShape (A : Realization.Gram) (c : ℝ) : Prop :=
  ∀ i j, i ≠ j → A.g i j ∈ Set.Icc (-32) (-1-c)

variable {A : Realization.Gram} {x : Vec} {c : ℝ}

theorem row_bounds (h : BoundedShape A c) (hx : Block A x) (i : Idx) :
    33*x i - 32 ≤ row A x i ∧ row A x i ≤ (2+c)*x i - (1+c) := by
  constructor
  · calc
      _ = ∑ j, ((if j = i then 33*x j else 0) - 32*x j) := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,hx.total]
        simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        by_cases he : j = i
        · subst j
          rw [if_pos rfl,A.diag]
          linarith
        · rw [if_neg he]
          linarith [mul_le_mul_of_nonneg_left (h i j (Ne.symm he)).1 (hx.nonneg j)]
  · calc
      _ ≤ ∑ j, ((if j = i then (2+c)*x j else 0) - (1+c)*x j) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases he : j = i
        · subst j
          rw [if_pos rfl,A.diag]
          linarith
        · rw [if_neg he]
          linarith [mul_le_mul_of_nonneg_left (h i j (Ne.symm he)).2 (hx.nonneg j)]
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,hx.total]
        simp

/-- All but a maximal barycentric coordinate are at most 1/2.
At least 1/33 of the mass is carried by those coordinates. -/
theorem form_bound (hc : 0 < c) (h : BoundedShape A c) (hx : Block A x) :
    c/66 ≤ -form A x x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have sm (j : Idx) (hj : j ≠ i) : row A x j ≤ -(c/2) := by
    have le : x j + x i ≤ 1 := by
      have s := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({j,i} : Finset Idx)) (f := x) (fun k _ _ => hx.nonneg k)
      simpa [hj,hx.total] using s
    have half : x j ≤ 1/2 := by linarith [hi j (Finset.mem_univ _)]
    nlinarith [(row_bounds h hx j).2]
  have hb : form A x x ≤ ∑ j, ((if j = i then (c/2)*x j else 0) - (c/2)*x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · rw [if_pos hj,sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos (hx.nonneg j) (hx.cut j)
    · rw [if_neg hj]
      linarith [mul_le_mul_of_nonneg_left (sm j hj) (hx.nonneg j)]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hx.total] at hb
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at hb
  have hmass : 33*x i ≤ 32 := by linarith [hx.cut i,(row_bounds h hx i).1]
  nlinarith

def wallBound (c : ℝ) := 32 / Real.sqrt (c/66)

theorem normalized_row (hc : 0 < c) (h : BoundedShape A c) (hx : Block A x)
    (i : Idx) : row A (Realization.normalize A x) i ∈ Set.Icc (-wallBound c) 0 := by
  have hp : 0 < Real.sqrt (c/66) := by positivity
  have he := Real.sqrt_le_sqrt (form_bound hc h hx)
  have he' := hp.trans_le he
  rw [Realization.normalize,row_scale]
  refine ⟨?_,mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr he').le (hx.cut i)⟩
  have hr : -32 ≤ row A x i := by linarith [(row_bounds h hx i).1,hx.nonneg i]
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (inv_pos.mpr he').le)
  rw [wallBound,mul_neg,neg_le_neg_iff,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  simpa only [one_div] using one_div_le_one_div_of_le hp he

variable {I : Type} {K : Set H}

/-- The columns of the developing frame give the labelled supporting
planes. The point uses the actual projectively normalized coordinates. -/
def DevelopedBlocks (K : Set H) (n : I → V4) (c : ℝ) : Prop :=
  ∀ y ∈ K, ∃ (A : Realization.Gram) (x : Piece A) (F : Vec →ₗ[ℝ] V4)
      (a : Idx → I), BoundedShape A c ∧
    (∀ v w, lorentz (F v) (F w) = form A v w) ∧
    (∀ i, n (a i) = F (Pi.single i 1)) ∧ y.val = F (Realization.normalize A x.val)

theorem nearby_of_blocks {n : I → V4} (hc : 0 < c) (h : DevelopedBlocks K n c) :
    Nearby K n (wallBound c) c := by
  intro y hy
  obtain ⟨A,x,F,a,hb,hF,ha,he⟩ := h y hy
  have near (i) : lorentz (n (a i)) y.val ∈ Set.Icc (-wallBound c) 0 := by
    rw [ha,he,hF]
    simpa [form,Pi.single_apply,ite_mul] using normalized_row hc hb x.property i
  refine ⟨a 0,a 1,?_,near 0,near 1⟩
  rw [ha,ha,hF]
  simpa [form,row,Pi.single_apply,ite_mul] using (hb 0 1 (by decide)).2

theorem null_of_blocks (hk : Convex ℝ (klein '' K)) {n : I → V4}
    (hn : ∀ i, lorentz (n i) (n i) = 1)
    (sep : ∀ i j, i ≠ j → lorentz (n i) (n j) ≤ -1)
    (hc : 0 < c) (h : DevelopedBlocks K n c) : NullAtInfinity K :=
  null_of_nearby hk n hn sep (by unfold wallBound; positivity) hc (nearby_of_blocks hc h)

end
end CFMP7.Descent.Rigidity
