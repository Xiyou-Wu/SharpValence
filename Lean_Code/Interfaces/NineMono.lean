import Lean_Code.Foundations.Geometry.Gram

/-! R2 lines 2699–2709, 2762. The single-variable monotonicity proof is
algebraic: bound the geometric mean of the old and new face discriminants
by the tangent to the square root at the old coordinate. -/
namespace CFMPA.Review.Nine
open CFMP7.Gram Real Set
variable {a b c d e f : ℝ}

theorem num_nonneg (ha : a ∈ Icc 1 2) (hb : b ∈ Icc 1 2)
    (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) : 0 ≤ num a b c d e f := by
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have low : 2 + a * 2 ≤ b*c + d*e + a*(b*e+c*d) := by
    have H := add_le_add (one_le_mul_of_one_le_of_one_le hb.1 he.1)
      (one_le_mul_of_one_le_of_one_le hc.1 hd.1)
    linarith only [mul_le_mul_of_nonneg_left H ha0,
      one_le_mul_of_one_le_of_one_le hb.1 hc.1, one_le_mul_of_one_le_of_one_le hd.1 he.1]
  unfold num
  nlinarith only [low,mul_le_mul_of_nonneg_left hf.2
    (by nlinarith [ha.1] : 0 ≤ a^2-1),mul_nonneg (sub_nonneg.mpr ha.2) (by linarith : 0 ≤ a+1)]

private theorem grad (ha : a ∈ Icc 1 2) (hb : b ∈ Icc 1 2)
    (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) :
    num a b c d e f * (b + a*d) ≤ (c + a*e) * face a b d := by
  have h1 : (1-d^2)*2 ≤ (1-d^2)*c :=
    mul_le_mul_of_nonpos_left hc.2 (by nlinarith [hd.1])
  have h2 := one_le_mul_of_one_le_of_one_le ha.1 he.1
  have hd0 : 0 ≤ d := by linarith [hd.1]
  have h3 := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hb.1 he.1) hd0
  have h4 := mul_le_mul_of_nonneg_right ha.1 hd0
  have h5 := mul_le_mul_of_nonneg_right hf.1 (by linarith [hb.1] : 0 ≤ b+a*d)
  have hn : 0 ≤ (1-d^2)*c+a*e+b*d*e+f*(b+a*d) := by
    linarith only [h1,h2,h3,h4,h5,hb.1,mul_nonneg (sub_nonneg.mpr hd.2)
      (by linarith : 0 ≤ d+1)]
  unfold num face
  linarith only [mul_nonneg (by nlinarith [ha.1] : 0 ≤ a^2-1) hn]

private theorem tangent (ha : a ∈ Icc 1 2) (hb : b ∈ Icc 1 2) (hd : d ∈ Icc 1 2) :
    √(face a b d) * √(face a 2 d) ≤ face a b d + (2-b)*(b+a*d) := by
  have hb' := face_pos ha.1 hb.1 hd.1
  have ht := face_pos ha.1 (show (1:ℝ) ≤ 2 by norm_num) hd.1
  have hs : 0 ≤ (a^2-1)*(d^2-1)*(2-b)^2 :=
    mul_nonneg (mul_nonneg (by nlinarith [ha.1]) (by nlinarith [hd.1])) (sq_nonneg _)
  have hu : 0 ≤ (2-b)*(b+a*d) :=
    mul_nonneg (sub_nonneg.mpr hb.2) (by nlinarith [hb.1,ha.1,hd.1])
  apply le_of_sq_le_sq _ (add_nonneg hb'.le hu)
  rw [mul_pow,sq_sqrt hb'.le,sq_sqrt ht.le]
  unfold face
  linarith only [hs]

theorem raise_b (ha : a ∈ Icc 1 2) (hb : b ∈ Icc 1 2)
    (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) : angle a 2 c d e f ≤ angle a b c d e f := by
  have hr := face_pos ha.1 hb.1 hd.1
  have hr' := face_pos ha.1 (show (1:ℝ) ≤ 2 by norm_num) hd.1
  have hs := face_pos ha.1 hc.1 he.1
  have H := mul_le_mul_of_nonneg_left (tangent ha hb hd) (num_nonneg ha hb hc hd he hf)
  have H' := mul_le_mul_of_nonneg_left (grad ha hb hc hd he hf) (sub_nonneg.mpr hb.2)
  have hnum : num a 2 c d e f = num a b c d e f + (2-b)*(c+a*e) := by unfold num; ring
  apply Real.arccos_le_arccos
  rw [div_le_div_iff₀ (sqrt_pos.mpr (mul_pos hr hs)) (sqrt_pos.mpr (mul_pos hr' hs)),
    sqrt_mul hr.le,sqrt_mul hr'.le,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hr)
  rw [hnum]
  have sq := congrArg (fun x => (num a b c d e f + (2-b)*(c+a*e))*x) (sq_sqrt hr.le)
  dsimp only at sq
  linarith only [H,H',sq]

theorem raise_to_beta (ha : a ∈ Icc 1 2)
    (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) : angle a 2 2 2 e f ≤ angle a 2 c d e f := by
  have ht : (2:ℝ) ∈ Icc 1 2 := ⟨by norm_num,le_rfl⟩
  have H := raise_b ha hc ht he hd hf
  calc
    _ = angle a 2 e 2 2 f := (angle_swap_root _ _ _ _ _ _).symm
    _ ≤ angle a d e 2 2 f := raise_b ha hd he ht ht hf
    _ = angle a 2 2 d e f := angle_swap_root _ _ _ _ _ _
    _ = angle a 2 2 e d f := (angle_swap_opp _ _ _ _ _ _).symm
    _ ≤ angle a c 2 e d f := H
    _ = angle a 2 c d e f := angle_swap_opp _ _ _ _ _ _

theorem raise_to_F (ha : a ∈ Icc 1 2) (hb : b ∈ Icc 1 2)
    (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) : angle a 2 2 2 2 1 ≤ angle a b c d e f := by
  have ht : (2:ℝ) ∈ Icc 1 2 := ⟨by norm_num,le_rfl⟩
  refine le_trans ?_ ((raise_to_beta ha hc hd he hf).trans (raise_b ha hb hc hd he hf))
  refine le_trans (b := angle a 2 2 2 2 f) ?_ ?_
  · apply Real.arccos_le_arccos
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    unfold num
    linarith only [mul_le_mul_of_nonneg_left hf.1 (by nlinarith [ha.1] : 0 ≤ a^2-1)]
  · have H := raise_b ha he ht ht ht hf
    calc
      _ = angle a 2 2 2 2 f := rfl
      _ ≤ angle a e 2 2 2 f := H
      _ = angle a 2 2 2 e f := by rw [angle_swap_opp a 2 e 2 2,angle_swap_root a 2 2 2 e]

end CFMPA.Review.Nine
#print axioms CFMPA.Review.Nine.raise_to_F
