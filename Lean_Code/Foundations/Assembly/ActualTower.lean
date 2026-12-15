import Lean_Code.Foundations.Combinatorics.StoneGallery
import Lean_Code.Foundations.Combinatorics.StepWindow
import Lean_Code.Foundations.Combinatorics.OrderedControl
import Lean_Code.Foundations.Geometry.DeckRead

noncomputable section
namespace CFMP7
open Assembly Combinatorics Combinatorics.StepTower Spec
open scoped Classical

theorem windows_exist : WindowsExist := by
  apply StepTower.windows
  intro T _ _ P seven Q rel base seq
  exact seq.tag_injective

theorem exhausts : Assembly.Exhausts := exhausts_of_windows windows_exist

namespace Assembly.Actual
variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
  (seven : Seven P) (rel : Relabel P (Glue.pairing Q))
attribute [local instance] Stage.finite Stage.live

def sequence (base : T) : Chain Q base := (chain_single seven rel base).choose

def raw (index : ℕ) (base : T) : Stage Q := (sequence seven rel base).stage index

theorem initial (base : T) : (raw seven rel 0 base).ball.blocks =
    {(sequence seven rel base).root.val} := (chain_single seven rel base).choose_spec

def tower : Growing rel := growing rel (sequence seven rel)
  (fun base => (sequence seven rel base).tag_injective)

theorem shell (index : ℕ) (base : T) : Shellable ((tower seven rel).w index base).l.ball :=
  (raw seven rel index base).level_shell rel

theorem faces (index : ℕ) (base : T) : ((tower seven rel).w index base).FullFaces :=
  (tower seven rel).fullFaces index base

theorem mesh (src : Stage Q) : ∃ points, Winding.Mesh src.ball points :=
  Winding.Radii.mesh_of_shell src.shell src.ok

def points (src : Stage Q) := (mesh src).choose

theorem mesh_points (src : Stage Q) : Winding.Mesh src.ball (points src) :=
  (mesh src).choose_spec

theorem control (src : Stage Q) (single : Flow.SingleCritical src.ball (points src))
    (double : Flow.DoubleExceptions src.ball) : Ball.Controlled src.ball (points src) :=
  Winding.Cut.control_shell_critical src.ok src.shell (mesh_points src).representative single double

theorem chosen (index : ℕ) (base : T)
    (hc : ∃ point, Ball.Controlled (raw seven rel index base).ball point) :
    ∃ point : ((tower seven rel).w index base).l.Rep,
      Ball.Controlled ((tower seven rel).w index base).l.ball point.val :=
  (raw seven rel index base).level_control rel hc

variable [Nonempty T]

theorem deck (hc : ∀ index base, ∃ point, Ball.Controlled (raw seven rel index base).ball point) :
    ∃ lengths, (canonical Q rel).up.LimitData lengths ∧
      (canonical Q rel).up.DeckDevelopment lengths := by
  let stages := tower seven rel
  letI := (canonical Q rel).count
  letI := Marking.countable_edges (canonical Q rel).R
  choose point bound using fun index base => chosen seven rel index base (hc index base)
  have compatible := (canonical Q rel).up.stages_of_chosen stages.exhaustion point bound
    stages.sectors_full
  obtain ⟨lengths,limit,subseq,mono,tends⟩ := (canonical Q rel).up.limit_data seven compatible
  exact ⟨lengths,limit,stages.deck_development point seven limit mono tends
    (shell seven rel) (fun index base cell mem => ((bound index base).2.1 cell mem).1)⟩

theorem pair (hc : ∀ index base, ∃ point, Ball.Controlled (raw seven rel index base).ball point) :
    ∃ lengths, (canonical Q rel).up.LimitData lengths ∧
      (canonical Q rel).up.PairDevelopment lengths := by
  obtain ⟨lengths,limit,development⟩ := deck seven rel hc
  exact ⟨lengths,limit,development.pairs limit⟩

end Assembly.Actual

open Assembly.Actual

theorem marked_pair_of_actual_control
    (bounds : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T) (seven : Seven P)
      (Q : Flags.Pairing T) (rel : Relabel P (Glue.pairing Q)) index base,
      ∃ point, Ball.Controlled (raw seven rel index base).ball point)
    (rigidity : Descent.Rigidity.CrossRigidity) : Spec.Full ∧ Spec.Partial := by
  suffices full : Spec.Full from ⟨full,partial_of_full full⟩
  intro T _ _ P orient seven
  obtain ⟨Q,numbering,compat⟩ := orient
  let rel : Relabel P (Glue.pairing Q) := ⟨numbering,compat⟩
  obtain ⟨lengths,limit,development⟩ := Actual.pair seven rel (bounds T P seven Q rel)
  obtain ⟨_,_,_,closed⟩ := Lifts.closed_of_pairs rigidity seven limit development
  exact closed.realized ⟨Q,numbering,compat⟩

theorem marked_pair_of_actual_stars
    (routes : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T) (seven : Seven P)
      (Q : Flags.Pairing T) (rel : Relabel P (Glue.pairing Q)) index base,
      let src := raw seven rel index base
      Flow.SingleCritical src.ball (points src) ∧ Flow.DoubleExceptions src.ball)
    (rigidity : Descent.Rigidity.CrossRigidity) : Spec.Full ∧ Spec.Partial := by
  apply marked_pair_of_actual_control _ rigidity
  intro T _ _ P seven Q rel index base
  obtain ⟨single,double⟩ := routes T P seven Q rel index base
  exact ⟨_,Actual.control (raw seven rel index base) single double⟩

end CFMP7
