import Lean_Code.Foundations.Annulus.Series
import Lean_Code.Foundations.Annulus.Data

/-! R1 §4. Pointwise forms of the radial and angular conjugate estimates.
They hold also at d = 0. No bound on a block coordinate occurs here. -/
namespace CFMP7.Annulus
open Real Set
noncomputable section

private theorem entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * log b - (b-a) ≤ a * log a := by
  have t := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at t
  have ht := mul_le_mul_of_nonneg_left t ha.le
  rw [mul_sub a (b/a), mul_div_cancel₀ _ ha.ne'] at ht
  linarith

theorem radial {t : ℝ} (ht : 0 ≤ t) (ht' : t < 2) (d : ℝ) :
    2*t*d - 8*B d ≤ psi t := by
  have hc := cosh_pos (d/2)
  have ep := exp_pos (d/2)
  have em := exp_pos (-(d/2))
  have p := entropy (a := 1+t/2) (by linarith) (div_pos ep hc)
  have m := entropy (a := 1-t/2) (by linarith) (div_pos em hc)
  rw [log_div ep.ne' hc.ne', log_exp] at p
  rw [log_div em.ne' hc.ne', log_exp] at m
  have hs : exp (d/2) / cosh (d/2) + exp (-(d/2)) / cosh (d/2) = 2 := by
    rw [← add_div, div_eq_iff hc.ne', cosh_eq]
    ring
  unfold B psi
  linarith

private def ang (t x : ℝ) := 4*t*arctan x - 4*log (1+x^2)

private theorem ang_deriv (t x : ℝ) :
    HasDerivAt (ang t) (4*(t-2*x)/(1+x^2)) x := by
  have hd := ((hasDerivAt_arctan x).const_mul (4*t)).sub
    (((((hasDerivAt_pow 2 x).const_add 1).log (by positivity))).const_mul 4)
  convert hd using 1
  norm_num
  ring

theorem angular (t d : ℝ) : 4*t*alpha d - 8*B d ≤ xi t := by
  have aux : ∀ x, ang t x ≤ ang t (t/2) := by
    intro x
    rcases le_total x (t/2) with h|h
    · apply increase h
      intro y hy
      exact ⟨_, ang_deriv t y, div_nonneg
        (mul_nonneg (by norm_num) (by linarith [hy.2])) (by positivity)⟩
    · have h' := increase h (f := fun z => -ang t z) (by
        intro y hy
        refine ⟨_, (ang_deriv t y).neg, neg_nonneg.mpr ?_⟩
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith [hy.1])) (by positivity))
      exact neg_le_neg_iff.mp h'
  have h := aux (sinh (d/2))
  unfold ang at h
  rw [show 1+sinh (d/2)^2 = cosh (d/2)^2 by linarith [cosh_sq_sub_sinh_sq (d/2)],
      log_pow, show (t/2)^2 = t^2/4 by ring] at h
  norm_num at h
  unfold alpha B xi
  linarith

def f (x : ℝ) := (1+x)*log (1+x) + (1-x)*log (1-x)

private theorem f_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt f (2*logRatio x) x := by
  have h1 := (hasDerivAt_id' x).const_add 1
  have h2 := (hasDerivAt_id' x).const_sub 1
  have hp : 0 < 1+x := by linarith
  have hm : 0 < 1-x := by linarith
  convert (h1.mul (h1.log hp.ne')).add (h2.mul (h2.log hm.ne')) using 1
  unfold logRatio
  field_simp
  ring

theorem f_upper {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    f x ≤ x^2 + x^4/(6*(1-x^2)) := by
  have hx2 : 0 < 1-x^2 := by nlinarith
  have hd := increase hx (f := fun y => y^2 + y^4/(6*(1-x^2)) - f y) (by
    intro y hy
    have hu := hy.2.trans_lt hx'
    have h := (logRatio_bounds hy.1 hu 1).2
    norm_num [oddSum] at h
    have hr : y^3 / (3*(1-y^2)) ≤ y^3 / (3*(1-x^2)) :=
      div_le_div_of_nonneg_left (pow_nonneg hy.1 _) (by positivity) (by nlinarith [hy.1,hy.2])
    refine ⟨_, ((hasDerivAt_pow 2 y).add
      ((hasDerivAt_pow 4 y).div_const (6*(1-x^2)))).sub (f_deriv hy.1 hu), ?_⟩
    norm_num
    have hr' : 4*y^3/(6*(1-x^2)) = 2*(y^3/(3*(1-x^2))) := by
      field_simp
      ring
    linarith)
  simpa [f] using hd

theorem radial_insert {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.26) (d : ℝ) :
    2*(t*d) - 8*B d ≤ 1.003*t^2 := by
  have hr := radial ht (by linarith) d
  change _ ≤ 4 * f (t/2) at hr
  have hu := f_upper (x := t/2) (by linarith) (by linarith)
  have hc : (t/2)^4 / (6*(1-(t/2)^2)) ≤ 0.003*(t/2)^2 := by
    have hk : (t/2)^2 ≤ (0.13:ℝ)^2 := by nlinarith
    rw [div_le_iff₀ (by linarith : 0 < 6*(1-(t/2)^2))]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (t/2))]
  linarith

theorem radial_single {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (d : ℝ) :
    x*d ≤ 2*B d + (19/18)*x^2 := by
  have hr := radial (t := 2*x) (by linarith) (by linarith) d
  change _ ≤ 4 * f (2*x/2) at hr
  rw [show 2*x/2 = x by ring] at hr
  have hu := f_upper hx (by linarith)
  have hc : x^4 / (6*(1-x^2)) ≤ x^2/18 := by
    have hk : x^2 ≤ 1/4 := by nlinarith
    rw [div_le_iff₀ (by linarith : 0 < 6*(1-x^2))]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg x)]
  linarith

theorem single_bound {ι : Type*} {I : Finset ι} {d μ : ι → ℝ} {H : ℝ}
    (hμ : ∀ i ∈ I, 0 ≤ μ i ∧ μ i ≤ 1/7)
    (hcost : ∑ i ∈ I, (μ i)^2 ≤ 3.2/7)
    (hp : ∑ i ∈ I, B (d i) ≤ H) (he : H ≤ ∑ i ∈ I, μ i * d i) :
    H ≤ 532/135 ∧ H < 4 := by
  have hs : ∀ i ∈ I, (7/2)*(μ i*d i) ≤ 2*B (d i) + ((19/18)*(7/2)^2)*(μ i)^2 := by
    intro i hi
    obtain ⟨hl,hu⟩ := hμ i hi
    linarith only [radial_single (x := (7/2)*μ i) (by linarith) (by linarith) (d i)]
  have h := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  constructor <;> linarith

end
end CFMP7.Annulus
