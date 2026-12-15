import Lean_Code.Proofs.Family.ObserverHomotopy

/-! R2 turn:lift on arbitrary growing windows in the actual lifted
component. In particular use the CFMP7.Assembly.Actual tower. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMP7.Assembly CFMPA.Descent.Actual CFMPA.Sharp Filter Topology
open scoped unitInterval Classical
variable {W J T : Type} {n : W → V4} {t : J → Tile n} {a b : W}
  {C : ℕ → W} {k : ℕ} {ω : Fin k → ℝ}

def LateTurn (R : TurnRing t a b C ω) (D : ℕ → Set J) :=
  ∀ (p : Poles n a b) (x : H), x ∈ interior (wallRegion n) →
    ∃ o : H, o.val = p.M.mulVec x.val ∧ p.Inside o ∧
    ∀ᶠ l in atTop, let O := p.outer t R.1.hn (D l)
      let z := p.z ∘ C
      (∃ γ : (i : Fin k) → Path (z i) (z (i.val+1)),
        ∀ i : Fin k, p.Viewed t O o (C i) (C (i.val+1)) (γ i)) ∧
      (∀ (i : Fin k) (γ : Path (z i) (z (i.val+1))),
        p.Viewed t O o (C i) (C (i.val+1)) γ →
        (∀ u, γ u ≠ 0) ∧ variation γ = (z (i.val+1) / z i).arg ∧
          variation γ = ω i ∧ |variation γ| < π) ∧
      (∀ γ : (i : Fin k) → Path (z i) (z (i.val+1)),
        (∀ i : Fin k, p.Viewed t O o (C i) (C (i.val+1)) (γ i)) →
        (∀ u, joinPath z k γ u ≠ 0) ∧ joinPath z k γ 0 = joinPath z k γ 1 ∧
        variation (joinPath z k γ) = 2*π)

theorem late_turn (R : TurnRing t a b C ω) (D : ℕ → Set J)
    (seen : ∀ j, ∀ᶠ l in atTop, j ∈ D l)
    (tree : ∀ l, ∀ i : Fin k, OuterTree t a b (D l) (C i) (C (i.val+1))) :
    LateTurn R D := by
  intro p x hx
  obtain ⟨o,he,ho⟩ := inside_coordinates R.1 p x hx
  refine ⟨o,he,ho,?_⟩
  filter_upwards [viewed_winding R p ho D seen] with l hl
  exact ⟨Classical.skolem.mp (fun i => hl.1 i (tree l i)),hl.2⟩

variable {P : Pairing T} {Q : Flags.Pairing T} {r : Relabel P (Glue.pairing Q)}

def window (s : Growing r) (y : T) (l : ℕ) : Set (Members Q y) :=
  Subtype.val ⁻¹' (s.w l y).seen

theorem window_finite (s : Growing r) (y : T) (l : ℕ) : (window s y l).Finite := by
  let H := s.w l y
  have h : H.seen.Finite :=
    Set.Finite.of_injOn (t := ↑H.l.ball.blocks) (fun u hu => H.mem u hu) H.unique
      (Finset.finite_toSet _)
  exact h.preimage Subtype.val_injective.injOn

theorem window_seen (s : Growing r) (y : T) (j : Members Q y) :
    ∀ᶠ l in atTop, j ∈ window s y l := by
  have h := s.eventually_seen j.val
  rw [j.property] at h
  exact h

end CFMPA.Quant.Axis.Poles
