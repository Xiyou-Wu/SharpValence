import Lean_Code.Foundations.Descent.GapMetric

namespace CFMP7.Descent.Rigidity
open CFMP7.Realization CFMP7.Kernel CFMP7.Frame CFMP7.Hyperbolic Real
noncomputable section

/-- Uniform two-sided comparison between hyperbolic distance and the
supremum norm in barycentric coordinates on a compact shape family. -/
theorem metric_comparison {b : ℝ} (hb : 1 < b) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ A : Realization.Gram, slots A ∈ shapeSet b →
      ∀ x y, Block A x → Block A y →
      dist x y ≤ r * distance A x y ∧ distance A x y ≤ R * dist x y := by
  obtain ⟨r,R,pr,pR,h⟩ := formGap_bound hb
  have hc := sub_pos.mpr hb
  refine ⟨64 / √r, √R / ((b-1)/132), by positivity, by positivity, ?_⟩
  intro A hA x y hx hy
  have ha := ordinary_of_shape hA
  have hd : 0 ≤ distance A x y := invCosh_nonneg (one_le_distCosh ha hx hy)
  have he := formGap_metric hc (bounded_of_shape hA) ha hx hy
  have hg := h A hA x y hx hy
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt pr.le]
    exact hg.1.trans he.2
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (√R),Real.sq_sqrt pR.le]
    exact he.1.trans hg.2

theorem change_hyperbolic {b : ℝ} (hb : 1 < b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A B, slots A ∈ shapeSet b → slots B ∈ shapeSet b →
      ∀ x y, Block A x → Block A y →
      distance B (changeBlock A B x) (changeBlock A B y) ≤ L * distance A x y := by
  obtain ⟨M,hM,m⟩ := change_lipschitz (sub_pos.mpr hb)
  obtain ⟨r,R,pr,pR,h⟩ := metric_comparison hb
  refine ⟨max 1 (R * M * r),le_max_left _ _,?_⟩
  intro A B hA hB x y hx hy
  have hd : 0 ≤ distance A x y := invCosh_nonneg (one_le_distCosh (ordinary_of_shape hA) hx hy)
  have he := m A B (bounded_of_shape hA) (bounded_of_shape hB) x y hx hy
  apply (h B hB _ _ (change_mem B hx) (change_mem B hy)).2.trans
  apply (mul_le_mul_of_nonneg_left he pR.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
  rw [mul_assoc (R*M),mul_assoc R]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h A hA _ _ hx hy).1 hM.le) pR.le

end
end CFMP7.Descent.Rigidity
