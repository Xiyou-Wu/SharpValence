import Lean_Code.Foundations.Descent.IdealDeck
import Lean_Code.Foundations.Descent.WallSeparation

/-! A complete plane in a development contributes its entire ideal
circle. Every finite point on it is a linear combination of two light
directions of that very circle. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Filter Topology
noncomputable section

def direction (v : V4) : Space := fun i => v i.succ / v 0

theorem timelike_lift {v : V4} (h : lorentz v v < 0) :
    ∃ (x : H) (a : ℝ), a ≠ 0 ∧ x.val = a • v ∧ klein x = direction v := by
  let a := (Real.sqrt (-lorentz v v))⁻¹
  have hn : v 0 ≠ 0 := by
    intro he
    unfold lorentz at h
    rw [he] at h
    nlinarith [sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 3)]
  have hp : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr h))
  have unit (b : ℝ) (hb : b^2 = a^2) : lorentz (b • v) (b • v) = -1 := by
    rw [lorentz_scale,lorentz_swap v _,lorentz_scale,← mul_assoc,← pow_two,hb]
    unfold a
    rw [inv_pow,Real.sq_sqrt (neg_nonneg.mpr h.le)]
    field_simp [h.ne]
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℝ, b^2 = a^2 ∧ 0 < b*v 0 := by
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact ⟨-a,neg_sq _,mul_pos_of_neg_of_neg (neg_neg_of_pos hp) hl⟩
    · exact ⟨a,rfl,mul_pos hp hl⟩
  have hn' := left_ne_zero_of_mul hb'.ne'
  exact ⟨⟨b • v,unit b hb,hb'⟩,b,hn',rfl,funext (fun i => mul_div_mul_left _ _ hn')⟩

theorem direction_unit {v : V4} (h : lorentz v v = 0) (ne : v ≠ 0) :
    (∑ i, direction v i ^ 2 = 1) ∧ v = v 0 • light (direction v) := by
  have hn : v 0 ≠ 0 := by
    intro he
    unfold lorentz at h
    rw [he] at h
    apply ne
    funext j
    fin_cases j
    · exact he
    · change v 1 = 0; nlinarith [sq_nonneg (v 2),sq_nonneg (v 3)]
    · change v 2 = 0; nlinarith [sq_nonneg (v 1),sq_nonneg (v 3)]
    · change v 3 = 0; nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
  constructor
  · rw [Fin.sum_univ_three]
    change (v 1/v 0)^2+(v 2/v 0)^2+(v 3/v 0)^2 = 1
    field_simp
    unfold lorentz at h
    linarith
  · funext i
    fin_cases i
    · change v 0 = v 0*1; ring
    · exact (mul_div_cancel₀ _ hn).symm
    · exact (mul_div_cancel₀ _ hn).symm
    · exact (mul_div_cancel₀ _ hn).symm

theorem circle_ideal {K : Set H} {n : V4} {u : Space}
    (hn : lorentz n n = 1) (inc : plane n ⊆ K) (hu : ∑ i, u i^2 = 1)
    (perp : lorentz (light u) n = 0) : u ∈ ideal K := by
  obtain ⟨x,hx⟩ := plane_point hn
  change lorentz x.val n = 0 at hx
  let f (t : ℝ) := light u + t • x.val
  have lim : Tendsto (fun t => direction (f t)) (𝓝[>] (0:ℝ)) (𝓝 u) := by
    have hc : ContinuousAt (fun t => direction (f t)) 0 := by
      have h0 : f 0 0 ≠ 0 := by simp [f,light]
      unfold direction
      have h : Continuous f := by unfold f; fun_prop
      fun_prop (disch := assumption)
    have hfu : direction (f 0) = u := by
      simp only [f,zero_smul,add_zero]
      funext i
      fin_cases i <;> exact div_one _
    rw [← hfu] -- limit value only
    exact hc.continuousWithinAt
  refine ⟨mem_closure_of_tendsto lim ?_,hu⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have he : lorentz (f t) (f t) < 0 := by
    have hh := (light_sign x.property.1 hu).mp x.property.2
    unfold f
    rw [lorentz_add,lorentz_scale,lorentz_swap (light u) _,lorentz_swap x.val _,
      lorentz_add,lorentz_scale,lorentz_add,lorentz_scale,x.property.1,light_null hu,
      lorentz_swap x.val (light u)]
    nlinarith [mul_neg_of_pos_of_neg ht hh]
  obtain ⟨y,a,_,hy,he'⟩ := timelike_lift he
  refine ⟨y,inc ?_,he'⟩
  change lorentz y.val n = 0
  rw [hy,lorentz_scale]
  unfold f
  rw [lorentz_add,lorentz_scale,hx,perp]
  ring

end
end CFMP7.Descent.Rigidity
