import Lean_Code.Foundations.Winding.LongAxis
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp

/-! R1 182–218. The argument works on the real locus as well. -/
namespace CFMP7.Winding
open Real

noncomputable def cross (i j k l : ℂ) : ℂ := (l - i) * (k - j) / ((l - j) * (k - i))

theorem cross_swap (i j k l : ℂ) : cross i j k l = cross k l i j := by
  unfold cross
  congr 1 <;> ring

/-- Two identities, the second excluding three simultaneous negative real cross ratios. -/
theorem cross_identities {u v a b : ℂ} (huv : v ≠ u) (hua : a ≠ u) (hub : b ≠ u)
    (hva : a ≠ v) (hvb : b ≠ v) (hab : b ≠ a) :
    cross u v a b * cross u a b v * cross u b v a = -1 ∧
    cross u v a b * cross u a b v = cross u v a b - 1 := by
  have h1 := sub_ne_zero.mpr huv
  have h2 := sub_ne_zero.mpr hua
  have h3 := sub_ne_zero.mpr hub
  have h4 := sub_ne_zero.mpr hva.symm
  have h5 := sub_ne_zero.mpr hvb
  have h6 := sub_ne_zero.mpr hab.symm
  unfold cross
  constructor <;> field_simp <;> ring

theorem angles_mul {x y z : ℂ} (h : x * y * z = -1) :
    ((x.arg + y.arg + z.arg : ℝ) : Angle) = (π : Angle) := by
  have hn : x * y * z ≠ 0 := by rw [h]; simp
  obtain ⟨hxy, hz⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [Angle.coe_add, Angle.coe_add, ← Complex.arg_mul_coe_angle hx hy,
    ← Complex.arg_mul_coe_angle hxy hz, h, Complex.arg_neg_one]

/-- Does not need a generic-position assumption. In particular A=0 is included. -/
theorem principal_sum {x y z : ℂ} (h : x * y * z = -1) (hxy : x * y = x - 1)
    (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) (hz : 0 ≤ z.im) :
    x.arg + y.arg + z.arg = π := by
  have h0 := Complex.arg_nonneg_iff.mpr hx
  have h1 := Complex.arg_nonneg_iff.mpr hy
  have h2 := Complex.arg_nonneg_iff.mpr hz
  have h3 := Complex.arg_le_pi x
  have h4 := Complex.arg_le_pi y
  have h5 := Complex.arg_le_pi z
  have hlt : x.arg + y.arg + z.arg < 3 * π := by
    by_contra! hge
    obtain ⟨xr, xi⟩ := Complex.arg_eq_pi_iff.mp (show x.arg = π by linarith)
    obtain ⟨yr, yi⟩ := Complex.arg_eq_pi_iff.mp (show y.arg = π by linarith)
    have hre := congrArg Complex.re hxy
    simp only [Complex.mul_re, xi, zero_mul, sub_zero, Complex.sub_re, Complex.one_re] at hre
    linarith [mul_pos_of_neg_of_neg xr yr]
  obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp (angles_mul h)
  rcases lt_trichotomy k 0 with hneg | hzero | hpos
  · have hm : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left hm pi_pos.le, pi_pos]
  · rw [hzero, Int.cast_zero, mul_zero] at hk
    exact sub_eq_zero.mp hk
  · have hm : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left hm pi_pos.le]

/-- The same integer works with axes interchanged when their real lifts agree. -/
theorem ideal_integers (C : Fin 3 → ℂ) (Δ : Fin 3 → Bool → ℝ)
    (hc : C 0 * C 1 * C 2 = -1) (h01 : C 0 * C 1 = C 0 - 1)
    (hi : ∀ i, 0 ≤ (C i).im)
    (hs : Δ 0 false + Δ 1 false + Δ 2 false = -π)
    (he : ∀ i, Δ i true = Δ i false)
    (ha : ∀ i, (Δ i false : Angle) = ((C i).arg : Angle)) :
    ∃ N : Fin 3 → ℤ, N 0 + N 1 + N 2 = -1 ∧
      ∀ i b, Δ i b = (C i).arg + 2 * π * N i := by
  choose N hN using fun i => Angle.angle_eq_iff_two_pi_dvd_sub.mp (ha i)
  have hl (i : Fin 3) : Δ i false = (C i).arg + 2 * π * N i := by linarith [hN i]
  refine ⟨N, winding_sum (fun i => Δ i false) (fun i => (C i).arg) N hs
    (principal_sum hc h01 (hi 0) (hi 1) (hi 2)) hl, ?_⟩
  intro i b
  cases b
  · exact hl i
  · exact (he i).trans (hl i)

end CFMP7.Winding
