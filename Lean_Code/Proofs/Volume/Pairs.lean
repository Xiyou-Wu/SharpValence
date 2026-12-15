import Lean_Code.Foundations.Geometry.Gram

/-! R2 §§9–10. All coordinates are local occurrences 01, 02, 03, 12, 13, 23,
as in CFMP7.Slot.endpoints. Opposite pairs are 05, 14 and 23 by slot number. -/
noncomputable section
namespace CFMPA.Volume

abbrev Six := Fin 6 → ℝ

def adj (f : ℝ → ℝ → ℝ) (y : Six) : ℝ :=
  f (y 0) (y 1) + f (y 0) (y 2) + f (y 0) (y 3) + f (y 0) (y 4) +
  f (y 1) (y 2) + f (y 1) (y 3) + f (y 1) (y 5) +
  f (y 2) (y 4) + f (y 2) (y 5) + f (y 3) (y 4) + f (y 3) (y 5) + f (y 4) (y 5)

def opp (f : ℝ → ℝ → ℝ) (y : Six) : ℝ :=
  f (y 0) (y 5) + f (y 1) (y 4) + f (y 2) (y 3)

def Ua := adj (fun a b => (a-b)^2)
def Uo := opp (fun a b => (a-b)^2)

def spread (y : Six) : ℝ :=
  ((y 0 + y 5) - (y 1 + y 4))^2 + ((y 0 + y 5) - (y 2 + y 3))^2 +
    ((y 1 + y 4) - (y 2 + y 3))^2

def D (y : Six) : ℝ := spread y + Uo y

def Q (x : Six) : ℝ :=
  -(1/192) * ∑ i, (x i)^4 + (1/32) *
    (opp (fun a b => a^2*b^2) x - adj (fun a b => a^2*b^2) x)

theorem spread_nonneg (y : Six) : 0 ≤ spread y := by unfold spread; positivity
theorem Uo_nonneg (y : Six) : 0 ≤ Uo y := by unfold Uo opp; positivity
theorem D_nonneg (y : Six) : 0 ≤ D y := add_nonneg (spread_nonneg y) (Uo_nonneg y)

theorem adjacent_identity (y : Six) : Ua y = 2 * Uo y + spread y := by
  unfold Ua Uo adj opp spread
  ring!

theorem D_eq (y : Six) : D y = Ua y - Uo y := by
  rw [adjacent_identity, D]
  ring!

theorem variance (y : Six) :
    (∑ i, (y i - (∑ j, y j)/6)^2) = Uo y / 2 + spread y / 6 := by
  simp only [Fin.sum_univ_succ, Uo, opp, spread]
  ring!

theorem D_zero_iff (y : Six) : D y = 0 ↔ ∀ i j, y i = y j := by
  constructor
  · intro h
    have hs : (∑ i, (y i - (∑ j, y j)/6)^2) = 0 := by
      rw [variance]
      unfold D at h
      linarith [spread_nonneg y, Uo_nonneg y]
    have he (i : Fin 6) : y i = (∑ j, y j)/6 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (y i - (∑ j, y j)/6))).mp hs i (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact fun i j => (he i).trans (he j).symm
  · intro h
    unfold D Uo spread opp
    rw [h 1 0, h 2 0, h 3 0, h 4 0, h 5 0]
    ring

theorem quartic_identity (x : Six) :
    192 * Q x = -10 * (∑ i, (x i)^4) + 3 * D (fun i => (x i)^2) := by
  simp only [Fin.sum_univ_succ, Q, D, spread, Uo, opp, adj]
  ring!

/-- The nonzero slack in the paper actually yields strictness without
needing strict derivative bounds for the change of variables. -/
theorem slack (z : Six) :
    (21/100 * Ua z - 44/125 * Uo z)/4 - (4*Ua z-3*Uo z)/300 =
      47/1200 * spread z + Uo z/3000 := by
  rw [adjacent_identity]
  ring!

theorem compare300 {z y : Six} {gap : ℝ}
    (hu : (21/100 * Ua z - 44/125 * Uo z)/4 ≤ gap)
    (ha : Ua y ≤ 4 * Ua z) (ho : 3 * Uo z ≤ Uo y) :
    D y / 300 ≤ gap ∧ (gap = D y / 300 → ∀ i j, y i = y j) := by
  have e := D_eq y
  have u := Uo_nonneg z
  have s := spread_nonneg z
  have a := adjacent_identity z
  constructor
  · linarith
  · intro h
    apply (D_zero_iff y).mp
    linarith [D_nonneg y]

end CFMPA.Volume
