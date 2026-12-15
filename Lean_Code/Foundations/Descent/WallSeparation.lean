import Lean_Code.Foundations.Descent.BlockWalls

/-! Disjoint complete supporting planes have separated outward normals.
Their product may equal -1 for an asymptotic pair. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

private theorem to_h {v : V4} (h : lorentz v v < 0) :
    ∃ (x : H) (a : ℝ), x.val = a • v := by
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
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact ⟨⟨_,unit (-a) (neg_sq _),mul_pos_of_neg_of_neg (neg_neg_of_pos hp) hl⟩,-a,rfl⟩
  · exact ⟨⟨_,unit a rfl,mul_pos hp hl⟩,a,rfl⟩

theorem plane_point {n : V4} (hn : lorentz n n = 1) : (plane n).Nonempty := by
  let o : V4 := ![1,0,0,0]
  have ho : lorentz o o = -1 := by change -(1*1)+(0:ℝ)*0+0*0+0*0 = -1; norm_num
  have he : lorentz o n = -n 0 := by
    change -(1*n 0) + 0*n 1 + 0*n 2 + 0*n 3 = -n 0
    ring
  let v := o+n 0 • n
  have hv : lorentz v n = 0 := by unfold v; rw [lorentz_add,lorentz_scale,hn,he]; ring
  have hu : lorentz v v < 0 := by
    conv_lhs => arg 1; unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap n v,hv,lorentz_swap o v]
    unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap n o,he,ho]
    nlinarith [sq_nonneg (n 0)]
  obtain ⟨x,a,hx⟩ := to_h hu
  refine ⟨x,?_⟩
  change lorentz x.val n = 0
  rw [hx,lorentz_scale,hv,mul_zero]

private theorem time_sign (x : H) {v : V4} (h : lorentz v v ≤ 0) :
    0 ≤ v 0 * (-lorentz v x.val) := by
  have hu := x.property.1
  have he : 2 * v 0 * x.val 0 * (-lorentz v x.val) +
      (x.val 0)^2 * lorentz v v - (v 0)^2 =
      (v 0 * x.val 1 - x.val 0 * v 1)^2 + (v 0 * x.val 2 - x.val 0 * v 2)^2 +
      (v 0 * x.val 3 - x.val 0 * v 3)^2 := by
    unfold lorentz at *
    linear_combination -(v 0)^2 * hu
  apply nonneg_of_mul_nonneg_left _ x.property.2
  nlinarith only [he,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x.val 0)) h,sq_nonneg (v 0),
    sq_nonneg (v 0*x.val 1-x.val 0*v 1), sq_nonneg (v 0*x.val 2-x.val 0*v 2),
    sq_nonneg (v 0*x.val 3-x.val 0*v 3)]

theorem separated_normals {n m : V4} (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (dis : Disjoint (plane n) (plane m)) (h : ∀ x ∈ plane n, lorentz x.val m ≤ 0)
    (g : ∀ y ∈ plane m, lorentz y.val n ≤ 0) : lorentz n m ≤ -1 := by
  obtain ⟨x,hx⟩ := plane_point hn
  obtain ⟨y,hy⟩ := plane_point hm
  have hx' : lorentz x.val m < 0 :=
    (h x hx).lt_of_ne (fun he => Set.disjoint_left.mp dis hx he)
  have hy' : lorentz y.val n < 0 :=
    (g y hy).lt_of_ne (fun he => Set.disjoint_left.mp dis he hy)
  change lorentz x.val n = 0 at hx
  change lorentz y.val m = 0 at hy
  let b := lorentz n m
  let v := m + (-b) • n
  have vn : lorentz v n = 0 := by
    unfold v b
    rw [lorentz_add,lorentz_scale,hn,lorentz_swap m n]
    ring
  have vm : lorentz v m = 1-b^2 := by
    unfold v b
    rw [lorentz_add,lorentz_scale,hm]
    ring
  have vv : lorentz v v = 1-b^2 := by
    conv_lhs => arg 1; unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap n v,lorentz_swap m v,vn,vm]
    ring
  have vx : lorentz v x.val = lorentz x.val m := by
    unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap n x.val,hx,lorentz_swap m x.val]
    ring
  have hnsp : lorentz v v ≤ 0 := by
    by_contra! hpos
    let a := -lorentz x.val m / lorentz v v
    let w := x.val + a • v
    have wn : lorentz w n = 0 := by unfold w; rw [lorentz_add,lorentz_scale,vn,hx]; ring
    have wm : lorentz w m = 0 := by
      unfold w a
      rw [lorentz_add,lorentz_scale,vm,← vv,div_mul_cancel₀ _ hpos.ne']
      ring
    have wv : lorentz v w = 0 := by
      unfold v
      rw [lorentz_add,lorentz_scale,lorentz_swap n w,lorentz_swap m w,wn,wm]
      ring
    have ww : lorentz w w < 0 := by
      conv_lhs => arg 1; unfold w
      rw [lorentz_add,lorentz_scale,wv,lorentz_swap x.val w]
      unfold w
      rw [lorentz_add,lorentz_scale,vx,x.property.1]
      have ap : 0 < a := div_pos (neg_pos.mpr hx') hpos
      linarith [mul_neg_of_pos_of_neg ap hx']
    obtain ⟨z,t,hz⟩ := to_h ww
    refine Set.disjoint_left.mp dis (show z ∈ plane n from ?_) (show z ∈ plane m from ?_)
    · change lorentz z.val n = 0
      rw [hz,lorentz_scale,wn,mul_zero]
    · change lorentz z.val m = 0
      rw [hz,lorentz_scale,wm,mul_zero]
  have zpos : 0 < v 0 := by
    have h1 := time_sign x hnsp
    rw [vx] at h1
    refine (nonneg_of_mul_nonneg_left h1 (neg_pos.mpr hx')).lt_of_ne ?_
    intro h0
    have hh := hnsp
    unfold lorentz at hh
    rw [← h0] at hh
    have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 2),sq_nonneg (v 3)]
    have a2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 3)]
    have a3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
    rw [← vx] at hx'
    simp [lorentz,← h0,a1,a2,a3] at hx'
  have sg := nonneg_of_mul_nonneg_right (time_sign y hnsp) zpos
  unfold v at sg
  rw [lorentz_add,lorentz_scale,lorentz_swap n y.val,lorentz_swap m y.val,hy] at sg
  have nb : b ≤ 0 := by
    by_contra! hpos
    linarith [mul_neg_of_pos_of_neg hpos hy']
  change b ≤ -1
  nlinarith

end
end CFMP7.Descent.Rigidity
