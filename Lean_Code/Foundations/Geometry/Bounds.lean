import Lean_Code.Foundations.Geometry.Gram
import Mathlib.Analysis.Real.Pi.Bounds

/-! R1 §5. A row cofactor expansion is enough when there is no obtuse angle.
    The alternative below does not need matrix norm estimates. -/
noncomputable section
namespace CFMP7.Gram
open Real

variable {a b c d e f : ℝ}

theorem face_lower (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    (a+1)^2 ≤ face a b d := by
  have H := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hb hd)
    (show 0 ≤ a by linarith)
  unfold face
  nlinarith only [H, hb, hd]

theorem root_lower (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    (a+1)^2 ≤ √(face a b d * face a c e) := by
  rw [Real.le_sqrt (sq_nonneg _) (mul_pos (face_pos ha hb hd) (face_pos ha hc he)).le,
    pow_two ((a+1)^2)]
  exact mul_le_mul (face_lower ha hb hd) (face_lower ha hc he) (sq_nonneg _)
    (face_pos ha hb hd).le

theorem sin_small : (49 : ℝ)/10000 < sin (1/200) := by
  linarith only [sin_gt_sub_cube (x := 1/200) (by norm_num) (by norm_num)]

theorem delta_obtuse (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hΔ : 0 ≤ delta a b c d e f) (hn : num a b c d e f < 0)
    (hu : angle a b c d e f ≤ π - 1/200) : 1/3000 < delta a b c d e f := by
  have hroot := Real.sqrt_pos.mpr (mul_pos (face_pos ha hb hd) (face_pos ha hc he))
  have ho : π / 2 < angle a b c d e f := by
    by_contra! h
    have H := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith only [angle_nonneg a b c d e f, Real.pi_pos] :
        -(π/2) ≤ angle a b c d e f) h
    rw [cos_angle ha hb hc hd he hΔ] at H
    exact (div_neg_of_neg_of_pos hn hroot).not_ge H
  have hs : 49/10000 < sin (angle a b c d e f) := by
    rw [← Real.sin_pi_sub (angle a b c d e f)]
    exact lt_of_lt_of_le sin_small (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [Real.pi_pos]) (by linarith only [ho]) (by linarith only [hu]))
  rw [sin_angle ha hb hc hd he hΔ, lt_div_iff₀ hroot] at hs
  have hpos : 0 < √(a^2-1) := pos_of_mul_pos_left
    (lt_trans (by positivity) hs) (Real.sqrt_nonneg _)
  have heq : √(a^2-1) ≤ a := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by linarith⟩
  have haux : 4 * √(a^2-1) ≤ √(face a b d * face a c e) :=
    le_trans (by nlinarith only [heq, sq_nonneg (a - 1)]) (root_lower ha hb hc hd he)
  have hlarge : 4 * (49/10000) < √(delta a b c d e f) := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [hs, haux]
  nlinarith only [hlarge, Real.sq_sqrt hΔ]

theorem cofactor_sum (a b c d e f : ℝ) :
    delta a b c d e f = face d e f + a * num f b d c e a +
      b * num e a d c f b + c * num d a e b f c := by
  unfold delta face num
  ring

/-- Only three uniform angle estimates are necessary. -/
theorem delta_lower (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hΔ : 0 ≤ delta a b c d e f)
    (h23 : angle f b d c e a ≤ π - 1/200)
    (h13 : angle e a d c f b ≤ π - 1/200)
    (h12 : angle d a e b f c ≤ π - 1/200) : 1/3000 < delta a b c d e f := by
  rcases lt_or_ge (num f b d c e a) 0 with p|p
  · rw [show delta a b c d e f = delta f b d c e a by unfold delta; ring] at hΔ ⊢
    exact delta_obtuse hf hb hd hc he hΔ p h23
  rcases lt_or_ge (num e a d c f b) 0 with q|q
  · rw [show delta a b c d e f = delta e a d c f b by unfold delta; ring] at hΔ ⊢
    exact delta_obtuse he ha hd hc hf hΔ q h13
  rcases lt_or_ge (num d a e b f c) 0 with r|r
  · rw [show delta a b c d e f = delta d a e b f c by unfold delta; ring] at hΔ ⊢
    exact delta_obtuse hd ha he hb hf hΔ r h12
  rw [cofactor_sum]
  have L : 4 ≤ face d e f := le_trans (by nlinarith only [hd]) (face_lower hd he hf)
  linarith only [L, mul_nonneg (zero_le_one.trans ha) p, mul_nonneg (zero_le_one.trans hb) q,
    mul_nonneg (zero_le_one.trans hc) r]

end CFMP7.Gram
