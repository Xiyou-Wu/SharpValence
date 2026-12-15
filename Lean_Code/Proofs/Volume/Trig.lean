import Lean_Code.Foundations.Geometry.Gram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace CFMPA.Volume
open Real

def range7 := Set.Icc (0:ℝ) (2*π/7)

theorem cos7 : 28/45 < cos (2*π/7) := by
  let t := 2*π/7
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ π := by unfold t; linarith [Real.pi_pos]
  have h₁ : cos t < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl ht' ht
  have h₂ : 1/2 ≤ cos t := by
    rw [← Real.cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi ht.le (by linarith [Real.pi_pos])
      (by unfold t; linarith [Real.pi_pos])
  have he : cos (2*(2*t)) = cos (3*t) := by
    rw [show 2*(2*t) = 2*π - 3*t by unfold t; ring, cos_two_pi_sub]
  rw [cos_two_mul, cos_two_mul, cos_three_mul] at he
  have hq : (cos t - 1) * (8*(cos t)^3+4*(cos t)^2-4*cos t-1) = 0 := by
    linarith only [he]
  have hc := (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr h₁.ne)
  change 28/45 < cos t
  by_contra! h
  have h₃ : 0 < 8*(cos t)^2 + (8*(28/45)+4)*cos t + (8*(28/45)^2+4*(28/45)-4) := by
    nlinarith
  linarith only [hc, mul_nonneg (sub_nonneg.mpr h) h₃.le]

theorem cos_bound {t : ℝ} (ht : t ∈ range7) : 28 / 45 < cos t :=
  cos7.trans_le (cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos]) ht.2)

private theorem half_tan {t : ℝ} (ht : t ∈ range7) :
    t*(1+cos t) ≤ 2*sin t ∧ t*sin t ≤ 2*(1-cos t) := by
  have h := le_tan (show 0 ≤ t/2 by linarith [ht.1])
    (show t/2 < π/2 by linarith [ht.2, Real.pi_pos])
  have hc : 0 < cos (t/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hs : 0 ≤ sin (t/2) := sin_nonneg_of_nonneg_of_le_pi
    (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at h
  have ht2 : t = 2*(t/2) := by ring
  have co : cos t = 2*cos (t/2)^2 - 1 := by rw [← cos_two_mul, ← ht2]
  have si : sin t = 2*sin (t/2)*cos (t/2) := by rw [← sin_two_mul, ← ht2]
  rw [co,si]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h hc.le]
  · linarith only [mul_le_mul_of_nonneg_right h hs, sin_sq_add_cos_sq (t/2)]

theorem sin_upper {t : ℝ} (ht : t ∈ range7) : 3*sin t ≤ t*(2+cos t) := by
  have mono : MonotoneOn (fun u => u*(2+cos u)-3*sin u) range7 := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun u => 2*(1-cos u)-u*sin u) (by fun_prop)
    · intro u _
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_id' u).mul ((hasDerivAt_cos u).const_add 2)).sub
        ((hasDerivAt_sin u).const_mul 3) using 1
      ring
    · intro u hu
      exact sub_nonneg.mpr (half_tan (interior_subset hu)).2
  have h := mono (show (0:ℝ) ∈ range7 from ⟨le_rfl, by positivity⟩) ht ht.1
  simpa [sub_nonneg] using h

def z (t : ℝ) := 2 * √(cos t)

theorem dz {t : ℝ} (ht : t ∈ range7) : HasDerivAt z (-(sin t / √(cos t))) t := by
  have hc : 0 < cos t := by linarith [cos_bound ht]
  unfold z
  convert ((hasDerivAt_cos t).sqrt hc.ne').const_mul 2 using 1
  ring

theorem sine_sqrt {t : ℝ} (ht : t ∈ range7) :
    t ≤ sin t / √(cos t) ∧ √3 * (sin t / √(cos t)) ≤ 2*t := by
  have hc := cos_bound ht
  have hp : 0 < cos t := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have h₀ := Real.sq_sqrt hp.le
  constructor
  · rw [le_div_iff₀ hs]
    have h₁ : 2*√(cos t) ≤ 1+cos t := by nlinarith only [h₀, sq_nonneg (√(cos t)-1)]
    linarith only [mul_le_mul_of_nonneg_left h₁ ht.1, (half_tan ht).1]
  · rw [← mul_div_assoc, div_le_iff₀ hs]
    have h₁ : √3 * (2+cos t) ≤ 6*√(cos t) := by
      have h₂ : cos t ^ 2 - 8*cos t + 4 < 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr (cos_le_one t))]
      have h₃ : (√3 * (2+cos t))^2 ≤ (6*√(cos t))^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), h₀]
        linarith
      nlinarith only [h₃, hs]
    linarith only [mul_le_mul_of_nonneg_left h₁ ht.1,
      mul_le_mul_of_nonneg_left (sin_upper ht) (Real.sqrt_nonneg 3)]

theorem z_dist_ordered {a b : ℝ} (ha : a ∈ range7) (hb : b ∈ range7) (hab : a ≤ b) :
    (a^2-b^2)^2 ≤ 4*(z a-z b)^2 ∧ 3*(z a-z b)^2 ≤ (a^2-b^2)^2 := by
  have m₁ : MonotoneOn (fun t => -2*z t-t^2) range7 := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => 2*(sin t/√(cos t))-2*t) (by unfold z; fun_prop)
    · intro t h
      apply HasDerivAt.hasDerivWithinAt
      convert ((dz (interior_subset h)).const_mul (-2)).sub (hasDerivAt_pow 2 t) using 1
      norm_num
    · intro t h
      linarith [(sine_sqrt (interior_subset h)).1]
  have m₂ : MonotoneOn (fun t => √3*z t+t^2) range7 := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => 2*t-√3*(sin t/√(cos t))) (by unfold z; fun_prop)
    · intro t h
      apply HasDerivAt.hasDerivWithinAt
      convert ((dz (interior_subset h)).const_mul (√3)).add (hasDerivAt_pow 2 t) using 1
      norm_num
      ring
    · intro t h
      linarith [(sine_sqrt (interior_subset h)).2]
  have p : 0 ≤ b^2-a^2 := by nlinarith [ha.1]
  have q : b^2-a^2 ≤ 2*(z a-z b) := by linarith [m₁ ha hb hab]
  have r : √3*(z a-z b) ≤ b^2-a^2 := by linarith [m₂ ha hb hab]
  constructor
  · linarith only [pow_le_pow_left₀ p q 2]
  · have u := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (by linarith : 0 ≤ z a-z b)) r 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at u
    linarith only [u]

theorem z_dist {a b : ℝ} (ha : a ∈ range7) (hb : b ∈ range7) :
    (a^2-b^2)^2 ≤ 4*(z a-z b)^2 ∧ 3*(z a-z b)^2 ≤ (a^2-b^2)^2 := by
  rcases le_total a b with h | h
  · exact z_dist_ordered ha hb h
  · rw [sub_sq_comm, sub_sq_comm (z a)]
    exact z_dist_ordered hb ha h
end CFMPA.Volume
