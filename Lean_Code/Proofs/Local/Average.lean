import Lean_Code.Proofs.Global.Reindex

/-! R2 §8, lines 1925–2022. The outer sum is a mean over occurrences. -/
noncomputable section
namespace CFMPA.Local
open CFMPA.Global CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Cell Real

/-- Uniform local input to the global inversion. -/
def LocalExpansion : Prop :=
  ∃ ρ B : ℝ, 0 < ρ ∧ 0 < B ∧ ∀ (L : Six) (r : ℝ), 0 < r → r ≤ ρ →
    (∀ i, 0 < L i) → (∀ i, L i ≤ r) → ∀ i,
    let y := fun j => (L (Slot.perm (Flags.pick i) j))^2
    |angle L i / L i - (1 - y 0/24 + (y 5 - (y 1+y 2+y 3+y 4))/8)| ≤ B * r^4

variable {T : Type} [Fintype T] (P : Pairing T)

/-- Mean dihedral angle. -/
def ell (e : Edge P) := 2 * π / degree P e

def mean (f : SlotAt T → ℝ) (e : Edge P) :=
  (∑ s ∈ slots P e, f s) / degree P e

/-- The four adjacent slots contribute positively, the opposite negatively. -/
def adjacentDiff (L : Edge P → ℝ) (s : SlotAt T) : ℝ :=
  let y := fun i => (localSix P L s i)^2
  y 1 + y 2 + y 3 + y 4 - y 5

def correction (L : Edge P → ℝ) (e : Edge P) : ℝ :=
  (L e)^2 / 24 + mean P (adjacentDiff P L) e / 8

theorem deg_pos (e : Edge P) : 0 < (degree P e : ℝ) := by
  exact_mod_cast degree_pos P e

theorem ell_pos (e : Edge P) : 0 < ell P e := div_pos (by positivity) (deg_pos P e)

theorem mean_const (c : ℝ) (e : Edge P) : mean P (fun _ => c) e = c := by
  rw [mean, Finset.sum_const, nsmul_eq_mul, div_eq_iff (deg_pos P e).ne', mul_comm]
  rfl

theorem mean_abs_le {f : SlotAt T → ℝ} {e : Edge P} {c : ℝ}
    (h : ∀ s ∈ slots P e, |f s| ≤ c) : |mean P f e| ≤ c := by
  rw [mean, abs_div, abs_of_pos (deg_pos P e), div_le_iff₀ (deg_pos P e)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact le_rfl

theorem mean_sub (f g : SlotAt T → ℝ) (e : Edge P) :
    mean P (fun s => f s - g s) e = mean P f e - mean P g e := by
  rw [mean, Finset.sum_sub_distrib, sub_div]
  rfl

theorem correction_eq (L : Edge P → ℝ) (e : Edge P) :
    correction P L e = (L e)^2 / 24 +
      1 / (8 * degree P e) * ∑ s ∈ slots P e, adjacentDiff P L s := by
  unfold correction mean
  ring

theorem correction_constant (c : ℝ) (e : Edge P) :
    correction P (fun _ => c) e = 5 / 12 * c^2 := by
  have he : adjacentDiff P (fun _ => c) = fun _ => 3*c^2 := by
    funext s
    simp only [adjacentDiff, localSix]
    ring
  rw [correction, he, mean_const]
  ring

theorem correction_lipschitz {L K : Edge P → ℝ} {D : ℝ}
    (h : ∀ e, |L e ^ 2 - K e ^ 2| ≤ D) (e : Edge P) :
    |correction P L e - correction P K e| ≤ D := by
  have hm : |mean P (adjacentDiff P L) e - mean P (adjacentDiff P K) e| ≤ 5 * D := by
    rw [← mean_sub]
    apply mean_abs_le
    intro s _
    have hl (i) : |localSix P L s i ^ 2 - localSix P K s i ^ 2| ≤ D := h _
    simp only [adjacentDiff]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (hl 1), abs_le.mp (hl 2), abs_le.mp (hl 3),
      abs_le.mp (hl 4), abs_le.mp (hl 5)]
  unfold correction
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hm, abs_le.mp (h e)]

theorem correction_bound {L : Edge P → ℝ} {r : ℝ} (h : ∀ i, 0 < L i)
    (hr : ∀ i, L i ≤ r) (e : Edge P) : |correction P L e| ≤ r^2 := by
  have hp (i) : |L i^2 - (0 : ℝ)^2| ≤ r^2 := by
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      sub_zero, abs_of_nonneg (sq_nonneg (L i))]
    exact pow_le_pow_left₀ (h i).le (hr i) 2
  simpa [correction_constant] using correction_lipschitz P (K := fun _ => 0) hp e

end CFMPA.Local
