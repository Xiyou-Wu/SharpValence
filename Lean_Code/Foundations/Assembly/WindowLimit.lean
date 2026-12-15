import Lean_Code.Foundations.Assembly.StageSequence
import Lean_Code.Foundations.Assembly.ClosedRoute
import Lean_Code.Foundations.Flow.ShellCritical
import Lean_Code.Foundations.Winding.ShellPacking

noncomputable section
namespace CFMP7.Assembly
open Combinatorics Spec Winding Filter
open scoped Classical

def RoutedLevel (s : Level) : Prop :=
  letI := s.finite
  Shellable s.ball ∧ Flow.DoubleExceptions s.ball ∧
  ∀ p, Mesh s.ball p → Flow.SingleCritical s.ball p

theorem RoutedLevel.control {s : Level} (h : RoutedLevel s) :
    ∃ p : s.Rep, Mesh s.ball p.val ∧ Ball.Controlled s.ball p.val := by
  letI := s.finite
  obtain ⟨sh,two,one⟩ := h
  obtain ⟨p,hp⟩ := Radii.mesh_of_shell sh s.ok
  exact ⟨⟨p,hp.representative⟩,hp,
    Cut.control_shell_critical s.ok sh hp.representative (one p hp) two⟩

variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
  {r : Relabel P (Glue.pairing Q)}

def WindowLimit (g : Growing r) (l : Growing.E Q → ℝ) : Prop :=
  ∃ (p : ∀ n i, (g.w n i).l.Rep) (φ : ℕ → ℕ), StrictMono φ ∧
    (∀ n i, Mesh (g.w n i).l.ball (p n i).val ∧
      Ball.Controlled (g.w n i).l.ball (p n i).val) ∧
    Tendsto ((fun n => g.lengths n (p n)) ∘ φ) atTop (nhds l)

theorem window_limit (h7 : Seven P) (g : Growing r)
    (h : ∀ n i, RoutedLevel (g.w n i).l) :
    ∃ l, (canonical Q r).up.LimitData l ∧ WindowLimit g l := by
  letI := (canonical Q r).count
  letI := Marking.countable_edges (canonical Q r).R
  choose p hp using fun n i => (h n i).control
  have H := (canonical Q r).up.stages_of_chosen g.exhaustion p (fun n i => (hp n i).2)
    g.sectors_full
  obtain ⟨l,hl,φ,hm,hφ⟩ := (canonical Q r).up.limit_data h7 H
  exact ⟨l,hl,p,φ,hm,hp,hφ⟩

end CFMP7.Assembly

namespace CFMP7
open Assembly Spec Combinatorics

theorem marked_pair_of_windows
    (windows : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
      Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
      ∃ g : Growing r, ∀ n i, RoutedLevel (g.w n i).l)
    (ends : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
      Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)) (g : Growing r)
        (l : Growing.E Q → ℝ), (canonical Q r).up.LimitData l →
        WindowLimit g l → (canonical Q r).up.PairDevelopment l)
    (rig : Descent.Rigidity.CrossRigidity) :
    Spec.Full ∧ Spec.Partial := by
  suffices hh : Spec.Full from ⟨hh,partial_of_full hh⟩
  intro T _ _ P o h7
  obtain ⟨Q,σ,h⟩ := o
  let r : Relabel P (Glue.pairing Q) := ⟨σ,h⟩
  obtain ⟨g,hg⟩ := windows T P h7 Q r
  obtain ⟨l,hl,hp⟩ := window_limit h7 g hg
  obtain ⟨_,_,_,hc⟩ := Lifts.closed_of_pairs rig h7 hl (ends T P h7 Q r g l hl hp)
  exact hc.realized ⟨Q,σ,h⟩

end CFMP7
