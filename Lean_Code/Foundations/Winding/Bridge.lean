import Lean_Code.Foundations.Winding.Principal

/-! R1 Lemma 1. Inputs are zero-free deformations, signs, endpoint normalizations and
relative homotopies. No winding integer or bound on any branch is supplied. -/
namespace CFMP7.Winding
open Real
open scoped unitInterval

/-- A terminal ray path in the *same* chart as the reference arc, up to a homotopy
through nonzero values fixing endpoints. The endpoint offsets belong to that chart. -/
def Tracks (S : Shrink) (l : ℝ) : Prop :=
  ∃ H : I × I → ℂ, Continuous H ∧ (∀ p, H p ≠ 0) ∧
    (∀ s, H (0,s) = S.ray (0,s)) ∧ (∀ t, H (t,0) = H (0,0)) ∧ (∀ t, H (t,1) = H (0,1)) ∧
    l = variation (fun s => H (1,s)) + S.startOffset 0 - S.endOffset 0

theorem Tracks.eq_lift {S : Shrink} {l : ℝ} (h : Tracks S l) : l = S.lift 0 := by
  obtain ⟨H, hc, hn, h0, hs, he, rfl⟩ := h
  exact S.transfer hc hn h0 (fun _ => rfl) hs he

/-- Γ can include the entire tagged splitting history. For a boundary pair only
one of the two orders has to collapse, and there is no tracking requirement. -/
structure WindingData {Γ : Type*} (inside : Fin 3 → Prop)
    (Final : Fin 3 → Bool → Γ → Prop) (L : Fin 3 → Bool → Γ → ℝ) where
  ideal : IdealMovie
  chart : Fin 3 → Bool → Shrink
  matchIdeal : ∀ i b, (fun s => (chart i b).ray (1,s)) = fun s => ideal.path i b (1,s)
  boundary : ∀ i, ¬ inside i → ∃ b, (chart i b).collapses
  track : ∀ i, inside i → ∀ b γ, Final i b γ → Tracks (chart i b) (L i b γ)

namespace WindingData
variable {Γ : Type*} {inside : Fin 3 → Prop} {Final : Fin 3 → Bool → Γ → Prop}
    {L : Fin 3 → Bool → Γ → ℝ} (W : WindingData inside Final L)
include W

theorem winding :
    ∃ N : Fin 3 → ℤ, N 0 + N 1 + N 2 = -1 ∧
      (∀ i, ¬ inside i → N i = 0) ∧
      ∀ i, inside i → ∀ b γ, Final i b γ →
        L i b γ = (W.chart i b).phi 0 + 2 * π * N i := by
  obtain ⟨N, hs, hn⟩ := W.ideal.winding
  have he (i : Fin 3) (b : Bool) :
      (W.chart i b).lift 0 = (W.chart i b).phi 0 + 2 * π * N i := by
    have hr : (W.ideal.ratio i 1).arg ∈ Set.Icc 0 π :=
      ⟨Complex.arg_nonneg_iff.mpr (W.ideal.upper i), Complex.arg_le_pi _⟩
    exact (W.chart i b).propagate hr (by rw [W.matchIdeal]; exact hn i b) 0
  refine ⟨N, hs, ?_, ?_⟩
  · intro i hi
    obtain ⟨b, hb⟩ := W.boundary i hi
    exact (W.chart i b).collapse_zero hb (he i b)
  · intro i hi b γ hf
    exact (W.track i hi b γ hf).eq_lift.trans (he i b)

theorem long :
    ∃ i, inside i ∧ ∀ b γ, Final i b γ → π ≤ |L i b γ| := by
  obtain ⟨N, hs, hb, hl⟩ := W.winding
  obtain ⟨i, hi, _, ha⟩ := long_axis inside N (fun i b => (W.chart i b).phi 0)
    Final L hs hb (fun i _ b => (W.chart i b).phi_range 0) hl
  exact ⟨i, hi, ha⟩

end WindingData
end CFMP7.Winding
