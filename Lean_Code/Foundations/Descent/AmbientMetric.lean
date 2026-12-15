import Lean_Code.Foundations.Descent.BoundaryMap
import Lean_Code.Foundations.Geometry.Metric

/-! R1 §7. The actual ambient metric of H³, separate from the
product metric used for the topology of hyperboloid coordinates. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Hyperbolic
noncomputable section

def hypDist (x y : H) := invCosh (-lorentz x.val y.val)

theorem product_one (x y : H) : 1 ≤ -lorentz x.val y.val := by
  have hx := x.property.1
  have hy := y.property.1
  have he : 2 * (-lorentz x.val y.val - 1) * (x.val 0*y.val 0) =
      (x.val 0-y.val 0)^2 +
      (x.val 0*y.val 1-y.val 0*x.val 1)^2 +
      (x.val 0*y.val 2-y.val 0*x.val 2)^2 +
      (x.val 0*y.val 3-y.val 0*x.val 3)^2 := by
    unfold lorentz at *
    linear_combination -(x.val 0)^2*hy - (y.val 0)^2*hx
  have hp := mul_pos x.property.2 y.property.2
  have h : 0 ≤ 2 * (-lorentz x.val y.val - 1) := by
    apply nonneg_of_mul_nonneg_left _ hp
    rw [he]
    positivity
  linarith

theorem hyp_distance : Distance hypDist :=
  fun x y => ⟨invCosh_nonneg (product_one x y),(invCosh_hyp (product_one x y)).1⟩

private theorem perp_bound (y : H) {u v : V4} (hu : lorentz u y.val = 0)
    (hv : lorentz v y.val = 0) :
    -(Real.sqrt (lorentz u u) * Real.sqrt (lorentz v v)) ≤ lorentz u v := by
  obtain ⟨pu,zu⟩ := tangent_positive y u hu
  obtain ⟨pv,zv⟩ := tangent_positive y v hv
  rcases pu.eq_or_lt with h|h
  · rw [zu h.symm];simp [lorentz]
  rcases pv.eq_or_lt with h'|h'
  · rw [zv h'.symm];simp [lorentz]
  let a := Real.sqrt (lorentz u u)
  let b := Real.sqrt (lorentz v v)
  have pa := Real.sqrt_pos.mpr h
  have pb := Real.sqrt_pos.mpr h'
  have ea : a^2 = lorentz u u := Real.sq_sqrt pu
  have eb : b^2 = lorentz v v := Real.sq_sqrt pv
  have orth : lorentz (b • u+a • v) y.val = 0 := by
    rw [lorentz_add,lorentz_scale,lorentz_scale,hu,hv];ring
  have hh := (tangent_positive y _ orth).1
  rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap u (_+_),lorentz_swap v (_+_),
    lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_scale,lorentz_scale,
    lorentz_swap v u,← ea,← eb] at hh
  change -(a*b) ≤ lorentz u v
  apply le_of_mul_le_mul_left _ (show 0 < a*b from mul_pos pa pb)
  linarith

private def tanAt (x y : H) := x.val + lorentz x.val y.val • y.val

private theorem tan_zero (x y : H) : lorentz (tanAt x y) y.val = 0 := by
  rw [tanAt,lorentz_add,lorentz_scale,y.property.1];ring

private theorem tan_form (x z y : H) : lorentz (tanAt x y) (tanAt z y) =
    lorentz x.val z.val + lorentz x.val y.val * lorentz z.val y.val := by
  conv_lhs => arg 1; unfold tanAt
  rw [lorentz_add,lorentz_scale,lorentz_swap y.val _,tan_zero,
    lorentz_swap x.val (tanAt z y),tanAt,lorentz_add,lorentz_scale,
    lorentz_swap z.val x.val,lorentz_swap y.val x.val]
  ring

theorem hyp_triangle (x y z : H) : hypDist x z ≤ hypDist x y + hypDist y z := by
  have h := perp_bound y (tan_zero x y) (tan_zero z y)
  rw [tan_form,tan_form,tan_form,x.property.1,z.property.1] at h
  have ha := product_one x y
  have hb := product_one z y
  have he := invCosh_cosh (add_nonneg (invCosh_nonneg ha) (invCosh_nonneg hb))
  rw [Real.cosh_add,(invCosh_hyp ha).1,(invCosh_hyp ha).2,
    (invCosh_hyp hb).1,(invCosh_hyp hb).2] at he
  unfold hypDist
  rw [lorentz_swap y.val z.val,← he]
  apply invCosh_mono (product_one x z)
  rw [neg_sq,neg_sq,show lorentz x.val y.val ^ 2 - 1 =
    -1 + lorentz x.val y.val * lorentz x.val y.val by ring,
    show lorentz z.val y.val ^ 2 - 1 = -1 + lorentz z.val y.val * lorentz z.val y.val by ring]
  linarith

structure Model where
  pt : H

instance modelMetric : MetricSpace Model where
  dist p q := hypDist p.pt q.pt
  dist_self p := by simp [hypDist,p.pt.property.1,invCosh]
  dist_comm p q := by unfold hypDist; rw [lorentz_swap]
  dist_triangle p q r := hyp_triangle _ _ _
  eq_of_dist_eq_zero := by
    rintro ⟨p⟩ ⟨q⟩ he
    have hh := klein_lower hyp_distance p q
    change hypDist p q = 0 at he
    rw [he,Real.cosh_zero,sub_self,mul_zero] at hh
    have h := nonpos_of_mul_nonpos_left hh (mul_pos p.property.2 q.property.2)
    have eq := klein_inj (dist_eq_zero.mp (show dist (klein p) (klein q) = 0 by nlinarith))
    rw [eq]

end
end CFMP7.Descent.Rigidity
