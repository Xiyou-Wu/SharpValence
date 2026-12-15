import Lean_Code.Proofs.B175.Final
import Lean_Code.Interfaces.Expected

namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel TopologicalSpace
open scoped Classical

private theorem measure_iff {T : Type} [Fintype T] (Q : Pairing T) :
    Realized Q ↔ ∃ L, Review.Measured Q L := by
  rw [realized_iff_geometry]
  exact exists_congr fun L => (Review.measured_iff Q L).symm

theorem sharp_expanded :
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
      (∀ e, n ≤ (slots Q e).card) → ∃ L, Review.Measured Q L} 7 :=
  by
    convert CFMPA.B175.sharp using 1
    ext n
    simp only [Set.mem_setOf,ManifoldGuarantees,OrientedManifold,FaceSigns,LocalHalfSpace,
      region,Strict,star,degree,measure_iff]
    congr! 20

end CFMPA.Sharp

#print axioms CFMPA.Sharp.sharp_expanded
