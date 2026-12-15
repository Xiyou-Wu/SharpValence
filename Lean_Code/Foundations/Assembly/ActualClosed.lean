import Lean_Code.Foundations.Descent.DeckRigid
import Lean_Code.Foundations.Flow.SingleStep
import Lean_Code.Foundations.Flow.DoubleStep

noncomputable section
namespace CFMP7
open Assembly Combinatorics Combinatorics.StepTower Spec Flow
open scoped Classical

namespace Assembly.Actual
variable {T : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
  (seven : Seven P) (rel : Relabel P (Glue.pairing Q))

theorem closed (bounds : ∀ index base, ∃ point, Ball.Controlled (raw seven rel index base).ball point) :
    ∃ X : Spec.Edge P → ℝ, Closed P X := by
  obtain ⟨lengths,limit,development⟩ := deck seven rel bounds
  obtain ⟨lower,_,_,solution⟩ := development.closed seven limit
  exact ⟨_,solution⟩

end Assembly.Actual

open Assembly.Actual

theorem marked_pair_of_control
    (bounds : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T) (seven : Seven P)
      (Q : Flags.Pairing T) (rel : Relabel P (Glue.pairing Q)) index base,
      ∃ point, Ball.Controlled (raw seven rel index base).ball point) : Spec.Full ∧ Spec.Partial := by
  suffices full : Spec.Full from ⟨full,partial_of_full full⟩
  intro T _ _ P orient seven
  apply (realized_iff_closed orient).mpr
  obtain ⟨Q,numbering,compat⟩ := orient
  let rel : Relabel P (Glue.pairing Q) := ⟨numbering,compat⟩
  exact Actual.closed seven rel (bounds T P seven Q rel)

theorem marked_pair_of_stars
    (routes : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T) (seven : Seven P)
      (Q : Flags.Pairing T) (rel : Relabel P (Glue.pairing Q)) index base,
      let src := raw seven rel index base
      SingleCritical src.ball (points src) ∧ DoubleExceptions src.ball) : Spec.Full ∧ Spec.Partial := by
  apply marked_pair_of_control
  intro T _ _ P seven Q rel index base
  obtain ⟨single,double⟩ := routes T P seven Q rel index base
  exact ⟨_,Actual.control (raw seven rel index base) single double⟩

end CFMP7
