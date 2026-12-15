import Lean_Code.Foundations.Flow.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! R1 §§3.2–3.4. The same row of the price table determines all four
    fractions. Zero-priced positions denote unavailable outlets, with
    zero reciprocal and zero contribution. -/
namespace CFMP7.Flow
open Finset
noncomputable section

inductive Side | N | M | S deriving DecidableEq
open Side

def ratio : Side → ℝ
  | N => 1
  | M => 5/2
  | S => 11/25

def D (r : ℝ) : ℝ := 1.408 + (1 + 1.330) * (1 + r)

def price : Side → Side → ℝ
  | N, M | M, N => 1.082
  | N, S | S, N => 0.972
  | M, M => 1.158
  | S, S => 0.931
  | M, S | S, M => 1.032
  | N, N => 1.016

inductive Row
  | two (left right : Side)
  | merge | single | nearPrivate | nearFrozen | waist
open Row

def cap : Row → ℝ
  | two i j => price i j
  | merge => 1.330
  | single => 1.408
  | nearPrivate | nearFrozen => 0.921
  | waist => 3.089

/-- Outlets 0,1 are private points, 2,3 the two faces. -/
def cost : Row → Fin 4 → ℝ
  | two i j => ![3.054, 3.054, D (ratio i), D (ratio j)]
  | merge => ![3.089, 0, D (ratio M)⁻¹, D (ratio M)⁻¹]
  | single => ![2.963, 0, 3.816, D (ratio S)⁻¹]
  | nearPrivate => ![3.054, 3.054, 3.738, 6.068]
  | nearFrozen => ![3.054, 2.944, 3.816, 6.068]
  | waist => ![3.089, 0, 0, 0]

def rate (t : Row) : ℝ := (∑ i, (cost t i)⁻¹)⁻¹
def fraction (t : Row) (i : Fin 4) : ℝ := rate t * (cost t i)⁻¹

theorem D_pos (i : Side) : 0 < ratio i ∧ 4.670 ≤ D (ratio i) ∧ 4.670 ≤ D (ratio i)⁻¹ := by
  cases i <;> norm_num [D, ratio]

theorem cost_nonneg (t : Row) (i : Fin 4) : 0 ≤ cost t i := by
  fin_cases i <;> cases t with
  | two a b => cases a <;> cases b <;> norm_num [cost, D, ratio]
  | _ => norm_num [cost, D, ratio]

set_option maxHeartbeats 800000 in
theorem rate_bounds (t : Row) : 0 < rate t ∧ rate t ≤ cap t := by
  cases t with
  | two a b => cases a <;> cases b <;>
      norm_num [rate, cost, cap, price, D, ratio, Fin.sum_univ_succ]
  | _ => norm_num [rate, cost, cap, D, ratio, Fin.sum_univ_succ]

theorem near_bounds : rate nearPrivate < 0.921 ∧ rate nearFrozen < 0.915 := by
  norm_num [rate, cost, Fin.sum_univ_succ]

theorem fraction_nonneg (t : Row) (i : Fin 4) : 0 ≤ fraction t i :=
  mul_nonneg (rate_bounds t).1.le (inv_nonneg.mpr (cost_nonneg t i))

theorem fraction_total (t : Row) : ∑ i, fraction t i = 1 := by
  have h : (∑ i, (cost t i)⁻¹) ≠ 0 := (inv_pos.mp (rate_bounds t).1).ne'
  simp only [fraction, ← Finset.mul_sum, rate, inv_mul_cancel₀ h]

theorem fraction_le_one (t : Row) (i : Fin 4) : fraction t i ≤ 1 :=
  (single_le_sum (f := fraction t) (fun j _ => fraction_nonneg t j) (mem_univ i)).trans_eq
    (fraction_total t)

theorem split_cost (t : Row) (w : ℝ) :
    ∑ i, cost t i * (w * fraction t i)^2 ≤ cap t * w^2 := by
  have h (i : Fin 4) :
      cost t i * (w * fraction t i)^2 = rate t * w^2 * fraction t i := by
    by_cases h0 : cost t i = 0
    · simp [fraction, h0]
    · unfold fraction
      field_simp
  simp only [h, ← Finset.mul_sum, fraction_total, mul_one]
  exact mul_le_mul_of_nonneg_right (rate_bounds t).2 (sq_nonneg _)

/-- The two sources of an M-spoke are charged in one and the same split. -/
theorem shared_face (i : Side) (P Q : ℝ) :
    (1+1.330)*(P+Q)^2 + 1.408*(P^2+Q^2) ≤
      D (ratio i)*P^2 + D (ratio i)⁻¹*Q^2 := by
  have h := sq_nonneg (ratio i * P - Q)
  cases i <;> norm_num [D, ratio] at * <;> nlinarith

theorem alone_face (i : Side) :
    1+2*(1.408:ℝ) ≤ D (ratio i) ∧ 1+2*(1.408:ℝ) ≤ D (ratio i)⁻¹ := by
  cases i <;> norm_num [D, ratio]

theorem empty_partner : (1:ℝ) + 1.330 + 1.408 = 3.738 := by norm_num

end
end CFMP7.Flow
