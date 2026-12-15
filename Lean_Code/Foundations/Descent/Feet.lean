import Lean_Code.Foundations.Descent.Linear
import Lean_Code.Foundations.Descent.Chart

/-! R1 §7. Uniqueness of a common perpendicular endpoint on a specified
oriented plane, via the equality case of two Lorentz projections. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

/-- On the orthogonal complement of a unit timelike vector, the Lorentz form
is positive definite. The right side in the proof is a sum of six squares. -/
theorem tangent_positive (x : H) (u : V4) (hu : lorentz u x.val = 0) :
    0 ≤ lorentz u u ∧ (lorentz u u = 0 → u = 0) := by
  let a := x.val
  have ha : lorentz a a = -1 := x.property.1
  have h0 : 0 < a 0 := x.property.2
  change lorentz u a = 0 at hu
  let R := (u 1 * a 2 - u 2 * a 1)^2 + (u 1 * a 3 - u 3 * a 1)^2 +
    (u 2 * a 3 - u 3 * a 2)^2
  have hR : 0 ≤ R := by unfold R; positivity
  have eq : lorentz u u * (a 0)^2 = (u 1)^2 + (u 2)^2 + (u 3)^2 + R := by
    unfold R
    unfold lorentz at *
    linear_combination - ((u 1)^2 + (u 2)^2 + (u 3)^2) * ha +
      (u 1*a 1 + u 2*a 2 + u 3*a 3 + u 0*a 0) * hu
  constructor
  · apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos h0)
    rw [eq]
    positivity
  · intro he
    rw [he, zero_mul] at eq
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 3)]
    have h3 : u 3 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    have ht : u 0 = 0 := by simpa [lorentz,h1,h2,h3,h0.ne'] using hu
    funext i
    fin_cases i
    · exact ht
    · exact h1
    · exact h2
    · exact h3

theorem projection (x : H) (n v : V4) (hn : lorentz n n = 1)
    (hx : x ∈ plane n) :
    0 ≤ lorentz v v + (lorentz v x.val)^2 - (lorentz v n)^2 ∧
    (lorentz v v + (lorentz v x.val)^2 - (lorentz v n)^2 = 0 →
      v + lorentz v x.val • x.val + (-lorentz v n) • n = 0) := by
  let u := v + lorentz v x.val • x.val + (-lorentz v n) • n
  change lorentz x.val n = 0 at hx
  have hu : lorentz u x.val = 0 := by
    simp only [u, lorentz_add, lorentz_scale, x.property.1, lorentz_swap n x.val, hx]
    ring
  have he : lorentz u u = lorentz v v + (lorentz v x.val)^2 - (lorentz v n)^2 := by
    have h1 : lorentz u v = lorentz v v + (lorentz v x.val)^2 - (lorentz v n)^2 := by
      simp only [u, lorentz_add, lorentz_scale, lorentz_swap x.val v, lorentz_swap n v]
      ring
    have h2 : lorentz u n = 0 := by
      simp only [u, lorentz_add, lorentz_scale, hn, hx]
      ring
    calc
      lorentz u u = lorentz v u + lorentz v x.val * lorentz x.val u +
          (-lorentz v n) * lorentz n u := by
        conv_lhs => arg 1; unfold u
        rw [lorentz_add, lorentz_add, lorentz_scale, lorentz_scale]
      _ = _ := by rw [lorentz_swap v u, lorentz_swap x.val u, lorentz_swap n u, hu, h2, h1]; ring
  have h := tangent_positive x u hu
  rw [he] at h
  exact h

variable {d : H → H → ℝ} {n m : V4} {x y : H}

private theorem lower (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (hx : x ∈ plane n) (hy : y ∈ plane m) :
    (lorentz m n)^2 ≤ (lorentz x.val y.val)^2 ∧
      ((lorentz m n)^2 = (lorentz x.val y.val)^2 →
        m + lorentz m x.val • x.val + (-lorentz m n) • n = 0) := by
  obtain ⟨hl, he⟩ := projection x n m hn hx
  have hr := (projection y m x.val hm hy).1
  rw [x.property.1, lorentz_swap x.val m] at hr
  rw [hm] at hl he
  refine ⟨by linarith, fun h => he ?_⟩
  linarith

private theorem eq_of_foot_coshes {u v : H} (hn : lorentz n n = 1)
    (hm : lorentz m m = 1) (hsep : lorentz m n < -1)
    (hx : x ∈ plane n) (hy : y ∈ plane m) (hu : u ∈ plane n) (hv : v ∈ plane m)
    (ex : lorentz x.val y.val = lorentz m n) (eu : lorentz u.val v.val = lorentz m n) :
    x = u := by
  have a := (lower hn hm hx hy).2 (by rw [ex])
  have b := (lower hn hm hu hv).2 (by rw [eu])
  have eq : lorentz m x.val • x.val = lorentz m u.val • u.val :=
    add_left_cancel (add_right_cancel (a.trans b.symm))
  have norm (z : H) : lorentz (lorentz m z.val • z.val) (lorentz m z.val • z.val) =
      -(lorentz m z.val)^2 := by
    rw [lorentz_scale, lorentz_swap z.val (_ • _), lorentz_scale, z.property.1]
    ring
  have poweq := norm x
  rw [eq, norm u, neg_inj] at poweq
  have ne : lorentz m x.val ≠ 0 := by
    have pos := (projection x n m hn hx).1
    rw [hm] at pos
    intro he
    rw [he] at pos
    nlinarith
  have eq0 := congrFun eq 0
  simp only [Pi.smul_apply, smul_eq_mul] at eq0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp poweq with he | he
  · rw [he] at eq
    exact Subtype.ext (smul_right_injective _ ne eq)
  · rw [he, neg_mul] at eq0
    exact ((mul_ne_zero ne (add_pos x.property.2 u.property.2).ne')
      (show lorentz m x.val * (x.val 0 + u.val 0) = 0 by linarith)).elim

/-- Any pair attaining the normal-product formula supplies the unique nearest
ordered foot. No extra assumption about the minimization problem is needed. -/
theorem unique_foot (hd : Distance d) (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (hsep : lorentz m n < -1) (hx : x ∈ plane n) (hy : y ∈ plane m)
    (ex : lorentz x.val y.val = lorentz m n) :
    Foot d (plane n) (plane m) x y ∧
      ∀ u v, Foot d (plane n) (plane m) u v → u = x := by
  have h : Foot d (plane n) (plane m) x y := by
    refine ⟨hx,hy,?_⟩
    intro u hu v hv
    have hl := (lower hn hm hu hv).1
    by_contra! hlt
    have he := (cosh_lt (hd u v).1 (hd x y).1).mpr hlt
    have hp : 0 < Real.cosh (d u v) := by rw [Real.cosh_eq]; positivity
    rw [(hd u v).2, (hd x y).2, ex] at he
    rw [(hd u v).2] at hp
    nlinarith
  refine ⟨h, ?_⟩
  rintro u v ⟨hu,hv,hh⟩
  have he := le_antisymm (hh _ hx _ hy) (h.2.2 _ hu _ hv)
  have hc := (hd u v).2
  rw [he, (hd x y).2, ex, neg_inj] at hc
  exact eq_of_foot_coshes hn hm hsep hu hv hx hy hc.symm ex

end
end CFMP7.Descent.Rigidity

