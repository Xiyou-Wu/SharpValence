import Lean_Code.Interfaces.Expected

/-! # The sharp valence bound for geometric ideal triangulations

These two propositions state the main results using the face pairing, the
edge equations and the measured realization. See Showcase_WithProofs.lean
for the proofs and docs/Results.md for the other results of the paper. -/

namespace SharpValence
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel TopologicalSpace CFMPA.Review
open scoped Classical

/-- Theorem 1.1. Valence at least seven gives a measured realization.
Its edge lengths are unique among positive solutions of the angle equations. -/
def MainStatement : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Pairing T),
    (∀ t j k, j ≠ k → ¬ Relation.EqvGen (Cross P) (t,j,k) (t,k,j)) →
    (∀ e, 7 ≤ (Finset.univ.filter (fun s => read P s = e)).card) →
    ∃ L : Spec.Edge P → ℝ, Measured P L ∧
      ∀ K : Spec.Edge P → ℝ, (∀ e, 0 < K e) →
        (∀ e, ∑ s ∈ Finset.univ.filter (fun s => read P s = e),
          dihedral P (fun a => Real.cosh (K a)) s = 2 * Real.pi) → K = L

/-- Corollary 1.2. Seven is the least uniform bound, even for orientable
manifolds with connected boundary admitting a strict angle structure. -/
def Sharpness : Prop :=
    IsLeast {n : ℕ | ∀ (T : Type) [Fintype T] [Nonempty T] (Q : Pairing T),
      ((∃ ε : T → ℤˣ, ∀ t i, ε (Q.mate t i) * Equiv.Perm.sign (Q.label t i) = -ε t) ∧
        CompactSpace (FixedCore Q) ∧ T2Space (FixedCore Q) ∧
        SecondCountableTopology (FixedCore Q) ∧ ConnectedSpace (FixedCore Q) ∧
        (∀ x : FixedCore Q,
          ∃ (U : Set (FixedCore Q)) (r : ℝ) (_ : IsOpen U) (hx : x ∈ U) (_ : 0 < r)
            (e : U ≃ₜ {v : Fin 3 → ℝ | (v 0)^2 + (v 1)^2 + (v 2)^2 < r^2 ∧
              (x ∈ boundary (standard_compatible Q) → 0 ≤ v 2)}),
            (e ⟨x,hx⟩).val = 0 ∧ ∀ z : U, z.val ∈ boundary (standard_compatible Q) ↔
              x ∈ boundary (standard_compatible Q) ∧ (e z).val 2 = 0) ∧
        IsConnected (boundary (standard_compatible Q))) →
      (∃ a : T × Fin 6 → ℝ, (∀ s, 0 < a s) ∧
        (∀ e, ∑ s ∈ slots Q e, a s = 2 * Real.pi) ∧
        ∀ x : T × Fin 4,
          ∑ s ∈ Finset.univ.filter (fun s : T × Fin 6 =>
            x.1 = s.1 ∧ (x.2 = (Slot.endpoints s.2).1 ∨ x.2 = (Slot.endpoints s.2).2)),
            a s < Real.pi) →
      (∀ e, n ≤ (slots Q e).card) → ∃ L, CFMPA.Review.Measured Q L} 7

end SharpValence
