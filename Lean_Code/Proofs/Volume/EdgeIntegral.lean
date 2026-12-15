import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Exact integral of the projective one-dimensional edge density. -/
noncomputable section
namespace CFMPA.Volume
open Real Set

def edgeQ (a u : ℝ) := 2*a*u*(1-u)-u^2-(1-u)^2
private def linU (a u : ℝ) := (1+a)*(2*u-1)

private theorem edge_factor {a s : ℝ} (hs : s^2 = a^2-1) (u : ℝ) :
    (s+linU a u)*(s-linU a u) = 2*(1+a)*edgeQ a u := by
  unfold edgeQ linU
  linarith only [hs]

private theorem linU_end {a : ℝ} (ha : 1 < a) :
    linU a (1/(1+a)) = -(a-1) ∧ linU a (a/(1+a)) = a-1 := by
  have hp : 0 < 1+a := by linarith
  unfold linU
  constructor <;> field_simp <;> ring

private theorem linU_pos {a s : ℝ} (ha : 1 < a) (hp : 0 < s) (hs : s^2 = a^2-1)
    {u : ℝ} (hu : u ∈ uIcc (1/(1+a)) (a/(1+a))) :
    0 < s+linU a u ∧ 0 < s-linU a u := by
  have h₀ : 0 < 1+a := by linarith
  have h₁ : a-1 < s := by nlinarith
  rw [uIcc_of_le (div_le_div_of_nonneg_right ha.le h₀.le)] at hu
  have he := linU_end ha
  have hm : Monotone (linU a) := fun x y h =>
    mul_le_mul_of_nonneg_left (by linarith) h₀.le
  constructor <;> linarith only [he.1,he.2,hm hu.1,hm hu.2,h₁]

theorem edgeQ_pos {a : ℝ} (ha : 1 < a) {u : ℝ} (hu : u ∈ uIcc (1/(1+a)) (a/(1+a))) :
    0 < edgeQ a u := by
  have hp : 0 < a^2-1 := by nlinarith
  have he := linU_pos ha (sqrt_pos.mpr hp) (sq_sqrt hp.le) hu
  have h := mul_pos he.1 he.2
  rw [edge_factor (sq_sqrt hp.le)] at h
  exact pos_of_mul_pos_right h (by linarith)

private def primitive (a s u : ℝ) := (log (s+linU a u) - log (s-linU a u))/(2*s)

private theorem primitive_deriv {a s : ℝ} (ha : 1 < a) (hp : 0 < s) (hs : s^2 = a^2-1)
    {u : ℝ} (hu : u ∈ uIcc (1/(1+a)) (a/(1+a))) :
    HasDerivAt (primitive a s) (1/edgeQ a u) u := by
  have hl : HasDerivAt (linU a) ((1+a)*2) u := by
    simpa [linU] using ((((hasDerivAt_id' u).const_mul 2).sub_const 1).const_mul (1+a))
  obtain ⟨hlp,hlm⟩ := linU_pos ha hp hs hu
  have hq := edgeQ_pos ha hu
  have hd := (((hl.const_add s).log hlp.ne').sub ((hl.const_sub s).log hlm.ne')).div_const (2*s)
  convert hd using 1
  field_simp
  linarith only [congrArg (fun x => s*x) (edge_factor hs u)]

theorem edge_integral {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ u in (1/(1+Real.cosh ℓ))..(Real.cosh ℓ/(1+Real.cosh ℓ)), 1/edgeQ (Real.cosh ℓ) u)
      = ℓ/Real.sinh ℓ := by
  have ha := Real.one_lt_cosh.mpr hℓ.ne'
  have hp := Real.sinh_pos_iff.mpr hℓ
  have hs := Real.sinh_sq ℓ
  have hc : ContinuousOn (fun u => 1/edgeQ (cosh ℓ) u)
      (uIcc (1/(1+cosh ℓ)) (cosh ℓ/(1+cosh ℓ))) :=
    continuousOn_const.div (by unfold edgeQ; fun_prop) (fun u hu => (edgeQ_pos ha hu).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hu => primitive_deriv ha hp hs hu)
    hc.intervalIntegrable]
  have h₁ : 0 < sinh ℓ - (cosh ℓ-1) := by nlinarith
  have h₂ : 0 < sinh ℓ + (cosh ℓ-1) := by linarith
  have he : log (sinh ℓ+(cosh ℓ-1)) - log (sinh ℓ-(cosh ℓ-1)) = ℓ := by
    rw [← log_div h₂.ne' h₁.ne',
      show (sinh ℓ+(cosh ℓ-1))/(sinh ℓ-(cosh ℓ-1)) = exp ℓ by
        rw [div_eq_iff h₁.ne',← cosh_add_sinh]
        linarith only [hs],log_exp]
  unfold primitive
  rw [(linU_end ha).1,(linU_end ha).2,← sub_eq_add_neg,sub_neg_eq_add,he]
  field_simp
  linarith only [he]

end CFMPA.Volume
