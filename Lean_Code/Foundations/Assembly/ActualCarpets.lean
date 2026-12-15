import Lean_Code.Foundations.Assembly.ActualTower
import Lean_Code.Foundations.Descent.FluxStepMarked

noncomputable section
namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity Descent.Rigidity.WallStep

theorem DeckDevelopment.carpets {T U E Γ : Type} [Fintype T] [Nonempty T]
    {P : Realization.Pairing T} {m : Lifts P U E Γ} {lengths : E → ℝ}
    (deck : m.DeckDevelopment lengths) (seven : Seven P) (limit : m.LimitData lengths) :
    m.MarkedCarpets lengths := by
  intro move edge
  obtain ⟨I,normal,perm,pair,map,bound,hn,cover,onto,lower,lips,images,src,dst⟩ := deck move edge
  have ne : pair 1 ≠ pair 0 := by
    intro eq
    have prod := src.product
    rw [eq,hn.1] at prod
    linarith [limit.2.1 edge]
  have dom := wall_domain hn.1 hn.boundary.1 hn.boundary.2 ne
  have walls : Walls (wallRegion normal) normal :=
    ⟨dom.closed,dom.inside,hn.1,hn.frontier,hn.boundary.1,fun index _ inside => inside index⟩
  obtain ⟨count,data⟩ := marked_of_planes seven limit walls dom.convex cover hyp_distance
    onto lower lips images src dst
  exact ⟨Other pair,count,data⟩

end CFMP7.Assembly.Lifts

namespace CFMP7
open Assembly Assembly.Actual Combinatorics Spec Descent.LogDisk Descent.Rigidity.WallStep
open Real MeasureTheory
open scoped Classical

theorem marked_pair_of_actual_lifts
    (bounds : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T) (seven : Seven P)
      (Q : Flags.Pairing T) (rel : Relabel P (Glue.pairing Q)) index base,
      ∃ point, Ball.Controlled (raw seven rel index base).ball point)
    (lifts : ∀ {I : Type} [Countable I] {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ}
      (tr : Descent.Rigidity.WallStep.Marked L M c r b s),
      ∃ (rev : Bool) (v : ℂ → ℝ), ContinuousOn v (Residue L c r) ∧
        (∀ x y, site x y ∈ Residue L c r →
          site (log ‖tr.map (site x y)‖) (y + v (site x y)) = orient rev (tr.map (site x y))) ∧
        volume (mixedH (Residue L c r) (radial tr.map)) = 0 ∧ volume (mixedV (Residue L c r) v) = 0) :
    Spec.Full ∧ Spec.Partial := by
  suffices full : Spec.Full from ⟨full,partial_of_full full⟩
  intro T _ _ P orientable seven
  obtain ⟨Q,numbering,compat⟩ := orientable
  let rel : Relabel P (Glue.pairing Q) := ⟨numbering,compat⟩
  obtain ⟨lengths,limit,deck⟩ := Actual.deck seven rel (bounds T P seven Q rel)
  obtain ⟨_,_,_,closed⟩ := (deck.carpets seven limit).closed_of_lifts limit lifts
  exact closed.realized ⟨Q,numbering,compat⟩

end CFMP7
