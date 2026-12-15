import Lean_Code.Foundations.Annulus.Conjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! R2 §6. Contribution of matched colour groups and per-disk charges. -/
namespace CFMPA.Quant
open Real Finset
noncomputable section

theorem weighted_sq {ι : Type*} (s : Finset ι) (m u : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) :
    (∑ i ∈ s, m i * u i)^2 ≤ (∑ i ∈ s, m i) * ∑ i ∈ s, m i * (u i)^2 := by
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul s hm
    (fun i hi => mul_nonneg (hm i hi) (sq_nonneg _)) (fun _ _ => by ring)

theorem lambda_pair {γ r : ℝ} (hr : |r| ≤ 1) (hg : 0 ≤ γ) :
    let a := √(1+γ^2+2*γ*r)
    let b := √(1+γ^2-2*γ*r)
    a^2+b^2 = 2*(1+γ^2) ∧ a ≤ 1+γ ∧ b ≤ 1+γ ∧ a+b ≤ 2*√(1+γ^2) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have h1 := mul_le_mul_of_nonneg_left hl hg
  have h2 := mul_le_mul_of_nonneg_left hu hg
  dsimp only
  have ep := sq_sqrt (show 0 ≤ 1+γ^2+2*γ*r by nlinarith [sq_nonneg (γ-1)])
  have em := sq_sqrt (show 0 ≤ 1+γ^2-2*γ*r by nlinarith [sq_nonneg (γ-1)])
  refine ⟨by linarith,le_of_sq_le_sq (by nlinarith) (by linarith),
    le_of_sq_le_sq (by nlinarith) (by linarith),le_of_sq_le_sq ?_ (by positivity)⟩
  nlinarith [sq_sqrt (by positivity : 0 ≤ 1+γ^2),
    sq_nonneg (√(1+γ^2+2*γ*r) - √(1+γ^2-2*γ*r))]

/-- Matched colours may have different numbers of physical representatives
on the two sides. The common list m records their totals, including colour zero. -/
theorem matched_charge {ι α β : Type*} (s : Finset ι) (m u v : ι → ℝ)
    (colour : ι → ℝ) (γ : ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
    (huv : ∀ i ∈ s, (u i)^2 + (v i)^2 = 2 + 2 * γ^2 * colour i)
    (H : Finset α) (H' : Finset β) (w : α → ℝ) (w' : β → ℝ)
    (hw : ∀ i ∈ H, 0 ≤ w i) (hw' : ∀ i ∈ H', 0 ≤ w' i)
    (eh : ∑ j ∈ H, w j = 2 * ∑ i ∈ s, m i * u i)
    (eh' : ∑ j ∈ H', w' j = 2 * ∑ i ∈ s, m i * v i) :
    (∑ j ∈ H, (w j)^2) + (∑ j ∈ H', (w' j)^2) ≤
      8 * (∑ i ∈ s, m i)^2 + 8 * γ^2 * (∑ i ∈ s, m i) * ∑ i ∈ s, m i * colour i := by
  apply le_trans (add_le_add (sum_sq_le_sq_sum_of_nonneg hw)
    (sum_sq_le_sq_sum_of_nonneg hw'))
  rw [eh,eh']
  have he : (∑ i ∈ s, m i * (u i)^2) + (∑ i ∈ s, m i * (v i)^2) =
      2 * (∑ i ∈ s, m i) + 2 * γ^2 * (∑ i ∈ s, m i * colour i) := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← mul_add,huv i hi]
    ring
  linarith only [weighted_sq s m u hm,weighted_sq s m v hm,
    congrArg (fun t => (∑ i ∈ s, m i)*t) he]

theorem apex_charge {b δ a w : ℝ} (hw : 0 ≤ w) (hb : b ≤ a)
    (hd : 0 ≤ δ) (hw' : w ≤ 2*b+2*δ) :
    w^2 ≤ 4*b^2 + ((2*a+2*δ)^2-4*a^2) := by
  nlinarith [mul_le_mul_of_nonneg_right hb hd]

def spread (h : ℝ) := arctan (sinh h)
def charge (h : ℝ) := log (cosh h)

theorem radial_charge {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 0.13) (h : ℝ) :
    w*h - charge h ≤ 1.003/2*w^2 := by
  have hy := CFMP7.Annulus.radial_insert (t := 2*w) (by linarith) (by linarith) (2*h)
  unfold CFMP7.Annulus.B at hy
  rw [show 2*h/2 = h by ring] at hy
  unfold charge
  linarith

theorem spread_sq {h : ℝ} (hh : 0 ≤ h) :
    (spread h)^2 ≤ 2 * charge h := by
  have hx : 0 ≤ sinh h := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  have he := CFMP7.Annulus.increase hx (f := fun z => log (1+z^2) - (arctan z)^2) (by
    intro z hz
    have hu := CFMP7.Annulus.atan_above hz.1 1 (by decide)
    norm_num [CFMP7.Annulus.oddSum] at hu
    refine ⟨_,((((hasDerivAt_pow 2 z).const_add 1).log (by positivity))).sub
      ((hasDerivAt_arctan z).pow 2), ?_⟩
    norm_num
    field_simp
    linarith)
  dsimp only at he
  rw [show 1+sinh h^2 = cosh h^2 by linarith [cosh_sq_sub_sinh_sq h],log_pow] at he
  norm_num at he
  unfold spread charge
  linarith

theorem angular_charge {h : ℝ} (hh : 0 ≤ h) (q b : ℝ) :
    2*q*(b*spread h)-charge h ≤ 2*q^2*b^2 := by
  linarith only [spread_sq hh,sq_nonneg (spread h-2*q*b)]

end
end CFMPA.Quant
