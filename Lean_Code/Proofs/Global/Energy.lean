import Lean_Code.Proofs.Global.Reindex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! R2, proposition 2.1, lines 258–280. The functional is a function of
actual lengths. Its normalization on ordinary tetrahedra and its convexity
and derivative on the orthant are separate explicit hypotheses.
Support argument adapted from CFMP8.Uniqueness to the closed orthant. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Cell Set Real

def angleForm (x : Six) : Six →L[ℝ] ℝ :=
  ∑ i, angle x i • (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ)

theorem angleForm_apply (x v : Six) : angleForm x v = ∑ i, v i * angle x i := by
  simp [angleForm, ContinuousLinearMap.sum_apply, mul_comm]

def orthant : Set Six := {x | ∀ i, 0 ≤ x i}

theorem support {c : Six → ℝ} (hc : ConvexOn ℝ orthant c) {x y : Six}
    (hx : x ∈ orthant) (hy : y ∈ orthant)
    (hd : HasFDerivAt c (angleForm x) x) :
    angleForm x (y - x) ≤ c y - c x := by
  let d : ℝ →ᵃ[ℝ] Six := AffineMap.lineMap x y
  have hline : HasDerivAt d (y - x) 0 := AffineMap.hasDerivAt_lineMap
  have hd' : HasFDerivAt c (angleForm x) (d 0) := by simpa [d] using hd
  have h0 : (0 : ℝ) ∈ d ⁻¹' orthant := by simpa [d] using hx
  have h1 : (1 : ℝ) ∈ d ⁻¹' orthant := by simpa [d] using hy
  have h := (hc.comp_affineMap d).le_slope_of_hasDerivAt h0 h1 zero_lt_one
    (hd'.comp_hasDerivAt (0 : ℝ) hline)
  simpa [d,slope_def_field] using h

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

def energy (c : Six → ℝ) (L : Edge P → ℝ) : ℝ :=
  (∑ t, c (pull P L t)) - 2 * π * ∑ e, L e

theorem form_total (L V : Edge P → ℝ) :
    (∑ t, angleForm (pull P L t) (pull P V t)) =
      ∑ e, V e * ∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s := by
  simp only [angleForm_apply,local_angle]
  exact sum_slots P V (dihedral P (Real.cosh ∘ L))

theorem form_solution {L : Edge P → ℝ}
    (he : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2 * π)
    (V : Edge P → ℝ) :
    (∑ t, angleForm (pull P L t) (pull P V t)) = 2 * π * ∑ e, V e := by
  rw [form_total P L V]
  simp only [he, ← Finset.sum_mul, mul_comm (∑ e, V e)]

theorem energy_min {c : Six → ℝ} (hc : ConvexOn ℝ orthant c)
    (hd : ∀ x : Six, (∀ i, 0 < x i) → HasFDerivAt c (angleForm x) x)
    {L : Edge P → ℝ} (hL : ∀ e, 0 < L e)
    (he : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2 * π)
    (K : Edge P → ℝ) (hK : ∀ e, 0 ≤ K e) : energy P c L ≤ energy P c K := by
  have hs : (∑ t, angleForm (pull P L t) (pull P (K - L) t)) ≤
      ∑ t, (c (pull P K t) - c (pull P L t)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    exact support hc (x := pull P L t) (y := pull P K t)
      (fun i => (hL _).le) (fun i => hK _) (hd _ fun i => hL _)
  rw [form_solution P he, Finset.sum_sub_distrib] at hs
  simp only [Pi.sub_apply, Finset.sum_sub_distrib] at hs
  unfold energy
  linarith

theorem energy_value {c vol : Six → ℝ} {L : Edge P → ℝ}
    (he : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2 * π)
    (hcv : ∀ t, c (pull P L t) = 2 * vol (pull P L t) +
      ∑ i, pull P L t i * angle (pull P L t) i) :
    energy P c L = 2 * ∑ t, vol (pull P L t) := by
  have h := form_solution P he L
  simp only [angleForm_apply] at h
  simp only [energy, hcv, Finset.sum_add_distrib, h, add_sub_cancel_right,
    Finset.mul_sum]

end CFMPA.Global
