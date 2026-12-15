import Lean_Code.Foundations.Geometry.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! R1 §5, length estimates. The real inverse hyperbolic sine is written
    in its logarithmic form. The maximum degree is not a universal constant. -/
noncomputable section
namespace CFMP7.Gram
open Real

variable {a b c d e f ℓ : ℝ}

theorem cosh_ge_one (x : ℝ) : 1 ≤ cosh x := by
  nlinarith only [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]

theorem cosh_gt_one {x : ℝ} (h : 0 < x) : 1 < cosh x := by
  have hs : 0 < sinh x := by
    rw [sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
  nlinarith only [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_pos_of_pos hs]

theorem cosh_upper (hl : 0 ≤ ℓ) (hu : ℓ ≤ 4) : cosh ℓ < 32 := by
  have hp : exp (1/16) ≤ 16/15 := by
    have H := Real.add_one_le_exp (-(1/16))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at H
    linarith only [H]
  have hc : exp 4 < 63 := by
    rw [show (4 : ℝ) = (64 : ℕ) * (1/16 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le hp 64) (by norm_num)
  rw [Real.cosh_eq]
  linarith only [Real.exp_le_exp.mpr hu, hc, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]

theorem delta_upper (ha : a ∈ Set.Icc (1:ℝ) 32) (hb : b ∈ Set.Icc (1:ℝ) 32)
    (hc : c ∈ Set.Icc (1:ℝ) 32) (hd : d ∈ Set.Icc (1:ℝ) 32)
    (he : e ∈ Set.Icc (1:ℝ) 32) (hf : f ∈ Set.Icc (1:ℝ) 32) :
    delta a b c d e f ≤ 16*32^4 := by
  have h1 := zero_le_one.trans ha.1
  have h2 := zero_le_one.trans hb.1
  have h3 := zero_le_one.trans hc.1
  have h4 := zero_le_one.trans hd.1
  have h5 := zero_le_one.trans he.1
  have h6 := zero_le_one.trans hf.1
  unfold delta
  refine le_trans (sub_le_self _ (by positivity)) ?_
  calc
    a^2 + b^2 + c^2 + d^2 + e^2 + f^2 - 1 + 2*(a*b*d + a*c*e + b*c*f + d*e*f) +
        2*(a*c*d*f + a*b*e*f + b*c*d*e) ≤ 32^2 + 32^2 + 32^2 + 32^2 + 32^2 + 32^2 - 1
        + 2*(32*32*32 + 32*32*32 + 32*32*32 + 32*32*32)
        + 2*(32*32*32*32 + 32*32*32*32 + 32*32*32*32) := by
      gcongr <;> first | exact ha.2 | exact hb.2 | exact hc.2 | exact hd.2 | exact he.2 | exact hf.2
    _ ≤ _ := by norm_num

def invSinh (x : ℝ) : ℝ := Real.log (x + √(x^2 + 1))

theorem invSinh_pos (ha : 0 < a) : 0 < invSinh a := by
  have h : 1 ≤ √(a^2+1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  exact Real.log_pos (by linarith)

theorem invSinh_le (ha : 0 ≤ a) (h : a ≤ sinh ℓ) : invSinh a ≤ ℓ := by
  have hq : √(a^2+1) ≤ cosh ℓ := by
    rw [Real.sqrt_le_iff, Real.cosh_sq]
    exact ⟨(Real.cosh_pos _).le, add_le_add_left (pow_le_pow_left₀ ha h 2) 1⟩
  apply (Real.log_le_iff_le_exp (show 0 < a + √(a^2+1) by positivity)).mpr
  rw [← Real.cosh_add_sinh]
  linarith only [hq,h]

theorem angle_length {θ : ℝ} (hθ : 0 ≤ θ) (hl : 0 ≤ ℓ)
    (ha : cosh ℓ ∈ Set.Icc (1:ℝ) 32) (hb : b ∈ Set.Icc (1:ℝ) 32)
    (hc : c ∈ Set.Icc (1:ℝ) 32) (hd : d ∈ Set.Icc (1:ℝ) 32)
    (he : e ∈ Set.Icc (1:ℝ) 32) (hf : f ∈ Set.Icc (1:ℝ) 32)
    (hΔ : 0 ≤ delta (cosh ℓ) b c d e f)
    (ht : θ ≤ angle (cosh ℓ) b c d e f) :
    sin θ/32^2 ≤ sinh ℓ := by
  have hs : 0 ≤ sinh ℓ := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  have hr := Real.sqrt_pos.mpr
    (mul_pos (face_pos ha.1 hb.1 hd.1) (face_pos ha.1 hc.1 he.1))
  rcases le_or_gt (angle (cosh ℓ) b c d e f) (π/2) with H|H
  · have hh := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] :
        -(π/2) ≤ θ) H ht
    rw [sin_angle ha.1 hb.1 hc.1 hd.1 he.1 hΔ, ← Real.sinh_sq, Real.sqrt_sq hs] at hh
    have H1 : 4 ≤ √(face (cosh ℓ) b d * face (cosh ℓ) c e) :=
      le_trans (by nlinarith only [ha.1]) (root_lower ha.1 hb.1 hc.1 hd.1 he.1)
    have H2 : √(delta (cosh ℓ) b c d e f) ≤ 4 * 32^2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith only [delta_upper ha hb hc hd he hf]⟩
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32^2)]
    refine hh.trans ((div_le_iff₀ hr).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left H1 hs, mul_le_mul_of_nonneg_left H2 hs]
  · have hu : angle (cosh ℓ) b c d e f ≤ π := Real.arccos_le_pi _
    have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt H (by linarith only [hu, Real.pi_pos])
    rw [cos_angle ha.1 hb.1 hc.1 hd.1 he.1 hΔ, div_neg_iff] at hneg
    have hn : num (cosh ℓ) b c d e f < 0 := hneg.resolve_left
      (fun h => h.2.not_ge hr.le) |>.1
    unfold num at hn
    rw [← Real.sinh_sq] at hn
    have hp : 2 ≤ b * e + c * d := by
      linarith only [one_le_mul_of_one_le_of_one_le hb.1 he.1,
        one_le_mul_of_one_le_of_one_le hc.1 hd.1]
    have hx : 4 < (sinh ℓ)^2 * 32 := by
      linarith only [hn, mul_le_mul_of_nonneg_left hf.2 (sq_nonneg (sinh ℓ)),
        one_le_mul_of_one_le_of_one_le hb.1 hc.1, one_le_mul_of_one_le_of_one_le hd.1 he.1,
        mul_le_mul_of_nonneg_right ha.1 (show 0 ≤ b*e+c*d by linarith only [hp]), hp]
    have hm : 1/32^2 ≤ sinh ℓ := by nlinarith only [hs,hx]
    exact (div_le_div_of_nonneg_right (Real.sin_le_one θ) (by norm_num : (0 : ℝ) ≤ 32^2)).trans hm

def degreeFloor (k : ℕ) := invSinh (sin (2*π/k)/32^2)

theorem degree_range {k : ℕ} (hk : 7 ≤ k) :
    0 < 2 * π / k ∧ 2 * π / k ≤ π / 2 := by
  have H : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (0 : ℝ) < k := by linarith
  refine ⟨by positivity, (div_le_iff₀ h).mpr ?_⟩
  nlinarith only [H, Real.pi_pos]

theorem degreeFloor_pos {k : ℕ} (hk : 7 ≤ k) : 0 < degreeFloor k := by
  obtain ⟨hp,hl⟩ := degree_range hk
  exact invSinh_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi hp
    (by linarith only [hl,Real.pi_pos])) (by norm_num))

theorem average_angle {k : ℕ} (hk : 7 ≤ k) (θ : Fin k → ℝ)
    (ht : ∑ i, θ i = 2 * π) : ∃ i, 2 * π / k ≤ θ i := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  haveI : NeZero k := ⟨by omega⟩
  by_contra! h
  have H := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => h i)
  rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hk'.ne'] at H
  exact H.false

theorem length_floor {k m : ℕ} (hk : 7 ≤ k) (hkm : k ≤ m)
    (θ : Fin k → ℝ) (ht : ∑ i, θ i = 2 * π) (hl : 0 ≤ ℓ) (hu : ℓ ≤ 4)
    (slots : ∀ i, ∃ b c d e f : ℝ, b ∈ Set.Icc (1:ℝ) 32 ∧ c ∈ Set.Icc (1:ℝ) 32 ∧
      d ∈ Set.Icc (1:ℝ) 32 ∧ e ∈ Set.Icc (1:ℝ) 32 ∧ f ∈ Set.Icc (1:ℝ) 32 ∧
      0 ≤ delta (cosh ℓ) b c d e f ∧ θ i = angle (cosh ℓ) b c d e f) :
    degreeFloor m ≤ ℓ := by
  obtain ⟨i,hi⟩ := average_angle hk θ ht
  obtain ⟨b,c,d,e,f,hb,hc,hd,he,hf,hΔ,hθ⟩ := slots i
  rw [hθ] at hi
  have H := degree_range (hk.trans hkm)
  unfold degreeFloor
  refine invSinh_le ?_ ?_
  · exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi H.1
      (by linarith only [H.2,Real.pi_pos])).le (by norm_num)
  apply angle_length H.1.le hl ⟨cosh_ge_one ℓ, (cosh_upper hl hu).le⟩ hb hc hd he hf hΔ
  exact le_trans (div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hkm)) hi

end CFMP7.Gram

