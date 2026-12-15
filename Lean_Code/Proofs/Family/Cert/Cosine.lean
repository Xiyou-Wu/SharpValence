import Lean_Code.Foundations.Geometry.Gram
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Adapted from phase8/dev/CFMP8/Check.lean. Integer lower bounds for
cosine with 44 doublings, 66 decimal digits of arithmetic and 20 digits
after the decimal point in the angle. Both signs and clipping allowed. -/
namespace CFMPA.Family.Cert
open CFMP7
def scale : ℤ := 1000000000000000000000000000000000000000000000000000000000000000000

def base (q : ℤ) : ℤ := scale + (-(q^2 * 100000000000000000000000000)) / 618970019642690137449562112

def step (u : ℤ) : ℤ :=
  if 0 ≤ u then (2 * u^2) / scale - scale else -scale

def lower (q : ℤ) : ℕ → ℤ
  | 0 => base q
  | k+1 => step (lower q k)

private theorem round_le (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem base_le (q : ℤ) :
    (base q : ℝ) / scale ≤ Real.cos ((q : ℝ) / 1759218604441600000000000000000000) := by
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  have h := round_le (-(q^2 * 100000000000000000000000000)) 618970019642690137449562112 (by norm_num)
  unfold base scale
  push_cast at h ⊢
  linarith

private theorem step_le (u : ℤ) (x : ℝ) (h : (u : ℝ) / scale ≤ Real.cos x) :
    (step u : ℝ) / scale ≤ Real.cos (2*x) := by
  unfold step
  split
  · next hu =>
      have h0 : 0 ≤ (u : ℝ) / scale := div_nonneg (by exact_mod_cast hu) (by unfold scale; norm_num)
      have hs := (sq_le_sq₀ h0 (h0.trans h)).2 h
      have hr := round_le (2*u^2) scale (by unfold scale; norm_num)
      rw [Real.cos_two_mul]
      unfold scale at hs hr ⊢
      push_cast at hs hr ⊢
      linarith
  · convert Real.neg_one_le_cos (2*x) using 1
    unfold scale
    norm_num

theorem lower_sound (q : ℤ) (k : ℕ) :
    (lower q k : ℝ) / scale ≤ Real.cos (2^k * ((q : ℝ) / 1759218604441600000000000000000000)) := by
  induction k with
  | zero => simpa [lower] using base_le q
  | succ k ih =>
    rw [lower, pow_succ', mul_assoc]
    exact step_le _ _ ih

def accepts (n p q : ℤ) : Bool :=
  let u := lower q 44
  decide (0 < p ∧ 0 ≤ q ∧ q ≤ 314159265358979323846 ∧
    ((n ≤ 0 ∧ 0 ≤ u) ∨ (0 ≤ n ∧ 0 ≤ u ∧ n^2 * scale^2 ≤ u^2 * p) ∨
     (n ≤ 0 ∧ u ≤ 0 ∧ u^2 * p ≤ n^2 * scale^2)))

theorem accepts_sound (n p q : ℤ) (h : accepts n p q = true) :
    (q : ℝ)/100000000000000000000 ≤ Real.arccos ((n : ℝ)/Real.sqrt p) := by
  simp only [accepts, decide_eq_true_eq] at h
  obtain ⟨hp,hq,hu,hc⟩ := h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hf : (0 : ℝ) < (scale : ℝ) := by unfold scale; norm_num
  have ht : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp'
  have cmp : (n : ℝ)/Real.sqrt p ≤ (lower q 44 : ℝ)/scale := by
    apply (div_le_div_iff₀ ht hf).2
    rcases hc with ⟨hn,hv⟩|⟨hn,hv,hs⟩|⟨hn,hv,hs⟩
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) hf.le)
        (mul_nonneg (by exact_mod_cast hv) ht.le)
    · apply (sq_le_sq₀ (mul_nonneg (by exact_mod_cast hn) hf.le)
          (mul_nonneg (by exact_mod_cast hv) ht.le)).1
      rw [mul_pow,mul_pow,Real.sq_sqrt hp'.le]
      exact_mod_cast hs
    · apply neg_le_neg_iff.mp
      apply (sq_le_sq₀ (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast hv) ht.le)) (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast hn) hf.le))).1
      rw [neg_sq, neg_sq, mul_pow, mul_pow, Real.sq_sqrt hp'.le]
      exact_mod_cast hs
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hu' : (q : ℝ) ≤ 314159265358979323846 := by exact_mod_cast hu
  have hcos := lower_sound q 44
  rw [show (2 : ℝ)^44 * ((q : ℝ) / 1759218604441600000000000000000000) = (q : ℝ)/100000000000000000000 by ring] at hcos
  have hh := Real.arccos_le_arccos (cmp.trans hcos)
  have h0 := div_nonneg hq' (by norm_num : (0 : ℝ) ≤ 100000000000000000000)
  rwa [Real.arccos_cos h0 (by linarith only [hu',Real.pi_gt_d20])] at hh

def test (n p q : ℤ) := decide (q ≤ 0) || accepts n p q

theorem test_sound (n p q : ℤ) (h : test n p q = true) :
    (q:ℝ) / 100000000000000000000 ≤ Real.arccos ((n:ℝ) / Real.sqrt p) := by
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by norm_num)).trans
      (Real.arccos_nonneg _)
  · exact accepts_sound n p q h

def validates (n p q : ℤ) : Bool :=
  test n p (q-1) && test (-n) p (314159265358979323846-q-2)

theorem validates_sound (n p q : ℤ) (h : validates n p q = true) :
    |Real.arccos ((n:ℝ) / Real.sqrt p) * 100000000000000000000 - (q:ℝ)| ≤ 3 := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  have H := test_sound n p _ hl
  have K := test_sound (-n) p _ hu
  push_cast at H K
  rw [neg_div,Real.arccos_neg] at K
  exact abs_le.mpr ⟨by linarith only [H],by linarith only [K,Real.pi_lt_d20]⟩

def D : ℤ := 10000000000000000000000000000000000000000
def tri (a b d : ℤ) := D*(a^2+b^2+d^2-D^2)+2*a*b*d
def intNum (a b c d e f : ℤ) := D*(b*c+d*e)+a*(b*e+c*d)-(a^2-D^2)*f
def node (a b c d e f q : ℤ) := validates (intNum a b c d e f) (tri a b d * tri a c e) q
noncomputable def coord (i : ℤ) : ℝ := (i : ℝ)/10^40

private theorem face_scaled (a b d : ℤ) :
    (tri a b d : ℝ) = 10^120 * Gram.face (coord a) (coord b) (coord d) := by
  unfold tri D coord Gram.face
  push_cast
  ring

private theorem num_scaled (a b c d e f : ℤ) :
    (intNum a b c d e f : ℝ) =
    10^120 * Gram.num (coord a) (coord b) (coord c) (coord d) (coord e) (coord f) := by
  unfold intNum D coord Gram.num
  push_cast
  ring

theorem node_sound (a b c d e f q : ℤ) (h : node a b c d e f q = true) :
    |Gram.angle (coord a) (coord b) (coord c) (coord d) (coord e) (coord f) *
      100000000000000000000 - (q:ℝ)| ≤ 3 := by
  have H := validates_sound _ _ _ h
  rw [Int.cast_mul, face_scaled, face_scaled, num_scaled, mul_mul_mul_comm,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10^120 * 10^120),
    Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 10^120),
    mul_div_mul_left _ _ (by norm_num : (10:ℝ)^120 ≠ 0)] at H
  exact H
end CFMPA.Family.Cert
