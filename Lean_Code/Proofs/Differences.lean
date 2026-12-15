import Lean_Code.Proofs.Change
import Lean_Code.Proofs.Family.Energy

/-! R2 Theorem 1.5. Half of the minimum energy is considered as a number
depending on the additive normalization b. The identification with the
volume of a hyperbolic manifold is a separate theorem. -/
noncomputable section
namespace CFMPA.Change
open CFMP7 CFMP7.Cell CFMPA.Global CFMPA.Family Real Set

def baseCost (n : ℕ) (b s v : ℝ) :=
  (n:ℝ) * (cov b ![s,v,v,v,v,v] + 2 * cov b ![s,s,v,v,v,v]) - 2*π*(s+v)

theorem base_diff (n : ℕ) (b s v : ℝ) (hv : 0 < v) (hs : v < s) :
    DifferentiableAt ℝ (fun t => baseCost n b t v) s := by
  have hp := hv.trans hs
  have h1 : ∀ i, 0 < (![s,v,v,v,v,v] : Six) i := by
    intro i
    fin_cases i <;> first | exact hp | exact hv
  have h2 : ∀ i, 0 < (![s,s,v,v,v,v] : Six) i := by
    intro i
    fin_cases i <;> first | exact hp | exact hv
  have d1 : DifferentiableAt ℝ (fun t : ℝ => (![t,v,v,v,v,v] : Six)) s := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> first | exact differentiableAt_id | exact differentiableAt_const _
  have d2 : DifferentiableAt ℝ (fun t : ℝ => (![t,t,v,v,v,v] : Six)) s := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> first | exact differentiableAt_id | exact differentiableAt_const _
  exact (((((cov_deriv b _ h1).differentiableAt.comp s d1).add
    (((cov_deriv b _ h2).differentiableAt.comp s d2).const_mul 2)).const_mul (n:ℝ)).sub
    ((differentiableAt_id.add_const v).const_mul (2*π)))

def value (n j : ℕ) (b : ℝ) := sInf {V | optimum (baseCost n b) b (2*(j:ℝ)) V}

theorem unique_value {base : ℝ → ℝ → ℝ} {b j x y : ℝ}
    (hx : optimum base b j x) (hy : optimum base b j y) : x = y := by
  obtain ⟨s,v,hv,hs,eq,hm⟩ := hx
  obtain ⟨t,u,hu,ht,eq',hm'⟩ := hy
  linarith only [hm' s v hv hs,hm t u hu ht,eq,eq']

theorem identifies {n j : ℕ} {b V : ℝ} (h : optimum (baseCost n b) b (2*(j:ℝ)) V) :
    value n j b = V := by
  have e : {x | optimum (baseCost n b) b (2*(j:ℝ)) x} = {V} := by
    ext x
    exact ⟨fun hx => unique_value hx h, fun hx => (show x = V from hx).symm ▸ h⟩
  rw [value,e,csInf_singleton]

variable {n : ℕ} [NeZero n]

theorem attained (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) (b : ℝ) :
    optimum (baseCost n b) b (2*(j:ℝ)) (value n j b) := by
  obtain ⟨s,v,hv,hs,h⟩ := minima hn hj b
  have m : optimum (baseCost n b) b (2*(j:ℝ)) (affine n j b s v / 2) := by
    refine ⟨s,v,hv,hs,?_,fun x y hy hx => ?_⟩
    · rw [mul_div_cancel₀ _ two_ne_zero]; rfl
    · rw [mul_div_cancel₀ _ two_ne_zero]
      exact h x y (hy.trans hx).le hy.le
  rw [identifies m]
  exact m

theorem actual (w : Word n) [Fintype (Spec.Edge (pairing w))] (b : ℝ)
    {L : Spec.Edge (pairing w) → ℝ} (h : Equations (pairing w) L) :
    value n (weight w) b = energy (pairing w) (cov b) L / 2 := by
  let s := L (ofBool w true)
  let v := L (ofBool w false)
  have he : energy (pairing w) (cov b) L = affine n (weight w) b s v := by
    exact (congrArg (energy (pairing w) (cov b)) (lengths_eq w L)).symm.trans
      (energy_affine w b s v)
  rw [he]
  apply identifies
  refine ⟨s,v,h.1 _,ordered w L h,?_,fun x y hy hx => ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]; rfl
  · rw [mul_div_cancel₀ _ two_ne_zero]
    exact affine_minimum w b L h x y (hy.trans hx).le hy.le

theorem difference_positive (hn : 2 ≤ n) {j : ℕ} (hj : j < n) (b : ℝ) :
    0 < value n (j+1) b - value n j b := by
  apply sub_pos.mpr
  apply increasing (attained hn hj.le b) (attained hn hj b)
  push_cast
  linarith

theorem difference_decreases (hn : 2 ≤ n) {j : ℕ} (hj : j + 2 ≤ n) (b : ℝ) :
    value n (j+2) b - value n (j+1) b < value n (j+1) b - value n j b := by
  apply concave (k := 2) _ (attained hn (show j+1 ≤ n by omega) b)
    _ two_pos (base_diff n b)
  · rw [show 2*((↑(j+1 : ℕ)):ℝ)-2 = 2*(j:ℝ) by push_cast; ring]
    exact attained hn (by omega) b
  · rw [show 2*((↑(j+1 : ℕ)):ℝ)+2 = 2*((↑(j+2 : ℕ)):ℝ) by push_cast; ring]
    exact attained hn hj b

end CFMPA.Change
