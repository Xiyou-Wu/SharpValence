import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! R1 §2. Separation of the integer winding argument from its geometric inputs. -/
namespace CFMP7.Winding
open Real

theorem winding_sum (Δ φ : Fin 3 → ℝ) (N : Fin 3 → ℤ)
    (hΔ : Δ 0 + Δ 1 + Δ 2 = -π) (hφ : φ 0 + φ 1 + φ 2 = π)
    (hl : ∀ i, Δ i = φ i + 2 * π * N i) :
    N 0 + N 1 + N 2 = -1 := by
  have h : (N 0 : ℝ) + N 1 + N 2 = -1 := by
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    linarith [hl 0, hl 1, hl 2]
  exact_mod_cast h

theorem neg_axis (inside : Fin 3 → Prop) (N : Fin 3 → ℤ)
    (hs : N 0 + N 1 + N 2 = -1)
    (hb : ∀ i, ¬ inside i → N i = 0) :
    ∃ i, inside i ∧ N i ≤ -1 := by
  have h : ∃ i, N i ≤ -1 := by
    by_contra ht
    push Not at ht
    have := ht 0
    have := ht 1
    have := ht 2
    omega
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by by_contra hn; have := hb i hn; omega, hi⟩

theorem neg_lift {N : ℤ} {Φ L : ℝ} (hn : N ≤ -1)
    (hl : L = Φ + 2 * π * N) : L ≤ Φ - 2 * π := by
  have h : (N : ℝ) ≤ -1 := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_left h pi_pos.le]

/-- Endpoints can lie at nonzero offsets; no monotonicity of the route is needed. -/
theorem end_offsets {N : ℤ} {Φ L k l α β : ℝ}
    (hn : N ≤ -1) (hl : L = Φ + 2 * π * N)
    (hk : |k| ≤ α) (he : |l| ≤ β) :
    2 * π - Φ - α - β ≤ |L + l - k| := by
  linarith [neg_lift hn hl, (abs_le.mp hk).1, (abs_le.mp he).2,
    neg_le_abs (L + l - k)]

/-- 'inside i' means both axes are interior. 'b' selects their order.
'Γ' may include a flow tag and every marked occurrence on its final branch. -/
theorem long_axis {Γ : Type*} (inside : Fin 3 → Prop) (N : Fin 3 → ℤ)
    (Φ : Fin 3 → Bool → ℝ) (Final : Fin 3 → Bool → Γ → Prop)
    (L : Fin 3 → Bool → Γ → ℝ)
    (hs : N 0 + N 1 + N 2 = -1)
    (hb : ∀ i, ¬ inside i → N i = 0)
    (hp : ∀ i, inside i → ∀ b, Φ i b ∈ Set.Icc 0 π)
    (hl : ∀ i, inside i → ∀ b γ, Final i b γ → L i b γ = Φ i b + 2 * π * N i) :
    ∃ i, inside i ∧ N i ≤ -1 ∧ ∀ b γ, Final i b γ → π ≤ |L i b γ| := by
  obtain ⟨i, hi, hn⟩ := neg_axis inside N hs hb
  refine ⟨i, hi, hn, fun b γ hf => ?_⟩
  linarith [(hp i hi b).2, neg_lift hn (hl i hi b γ hf), neg_le_abs (L i b γ)]

end CFMP7.Winding
