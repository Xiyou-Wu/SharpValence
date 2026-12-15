import Lean_Code.Proofs.Sharp.Expanded
import Lean_Code.Proofs.B175.Counts
import Lean_Code.Proofs.B175.Paper

/-! Independent specification of the CFMP-B v3 pairing used in R2.
The edge equivalence records all multiplicities and the final obstruction
uses the measured realization predicate. -/
noncomputable section
namespace CFMPA.Review.Witness
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel TopologicalSpace
open CFMPA.B175
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

theorem example_175 :
    ∃ Q : Pairing (Fin 175),
      (∃ ε : Fin 175 → ℤˣ, ∀ t i, ε (Q.mate t i) * Equiv.Perm.sign (Q.label t i) = -ε t) ∧
      Orientation.RegularOrientation Q ∧
      CompactSpace (FixedCore Q) ∧ T2Space (FixedCore Q) ∧
      SecondCountableTopology (FixedCore Q) ∧ ConnectedSpace (FixedCore Q) ∧
      (∀ x : FixedCore Q,
        ∃ (U : Set (FixedCore Q)) (r : ℝ) (_ : IsOpen U) (hx : x ∈ U) (_ : 0 < r)
          (e : U ≃ₜ {v : Fin 3 → ℝ | (v 0)^2 + (v 1)^2 + (v 2)^2 < r^2 ∧
            (x ∈ boundary (standard_compatible Q) → 0 ≤ v 2)}),
          (e ⟨x,hx⟩).val = 0 ∧ ∀ z : U, z.val ∈ boundary (standard_compatible Q) ↔
            x ∈ boundary (standard_compatible Q) ∧ (e z).val 2 = 0) ∧
      IsConnected (boundary (standard_compatible Q)) ∧
      (∃ a : Fin 175 × Fin 6 → ℝ, (∀ s, 0 < a s) ∧
        (∀ e, ∑ s ∈ slots Q e, a s = 2 * Real.pi) ∧
        ∀ x : Fin 175 × Fin 4,
          ∑ s ∈ Finset.univ.filter (fun s : Fin 175 × Fin 6 =>
            x.1 = s.1 ∧ (x.2 = (Slot.endpoints s.2).1 ∨ x.2 = (Slot.endpoints s.2).2)),
            a s < Real.pi) ∧
      (∃ w : Spec.Edge Q ≃ Fin 147, ∀ e, (slots Q e).card =
        if (w e).val < 144 then 6 else if (w e).val = 144 then 20 else 83) ∧
      ¬ ∃ L, Measured Q L := by
  obtain ⟨hs,hc,ht,hb,conn,ch,bconn⟩ := CFMPA.B175.example_manifold
  refine ⟨P,hs,(Orientation.regular_iff_orientable _).mpr oriented,hc,ht,hb,conn,ch,
    bconn,?_,⟨Equiv.ofBijective weightId edge_bijective,valences⟩,?_⟩
  · obtain ⟨a,pos,sm,atv⟩ := CFMPA.B175.example_strict
    refine ⟨a,pos,sm,fun x => ?_⟩
    have eq : Finset.univ.filter (fun s : Fin 175 × Fin 6 =>
            x.1 = s.1 ∧ (x.2 = (Slot.endpoints s.2).1 ∨ x.2 = (Slot.endpoints s.2).2)) =
        CFMPA.Sharp.star x := by
      ext k
      simp only [Finset.mem_filter,CFMPA.Sharp.star,CFMPA.Sharp.touches]
    rw [eq]
    exact atv x
  rintro ⟨L,hL⟩
  exact CFMPA.B175.example_bad ⟨L,(measured_iff P L).mp hL⟩

end CFMPA.Review.Witness
#print axioms CFMPA.Review.Witness.example_175
