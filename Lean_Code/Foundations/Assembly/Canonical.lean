import Lean_Code.Foundations.Assembly.Reduction
import Lean_Code.Foundations.Combinatorics.Component

noncomputable section
namespace CFMP7.Assembly
open Combinatorics Spec
variable {T : Type} [Fintype T] {P : Realization.Pairing T}

/-- The group presentation uses face inverses and full cycles.
One does not assume that vertex or edge names are injective in a block. -/
def canonical (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)) : Tower P :=
  ⟨Q,r,Component.Sheet Q,Component.Move Q,Component.countable Q,
    Component.restricted Q,Component.mark Q,Component.unbranched Q,
    Component.act Q,Component.onto Q,fun _ _ => rfl,Component.transitive Q⟩
theorem tower_nonempty (o : Orientable P) : Nonempty (Tower P) := by
  obtain ⟨Q,σ,h⟩ := o
  exact ⟨canonical Q ⟨σ,h⟩⟩

/-- Sufficient canonical specializations of Towers. -/
def Exhausts : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
    Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
    ∃ s : (canonical Q r).up.Exhaustion, (canonical Q r).up.Sectors s

def EndsExist : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
    Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
    (canonical Q r).GeometricEnds

theorem towers_of_canonical (hx : Exhausts) (he : EndsExist) : Towers := by
  intro T _ _ P o h7
  obtain ⟨Q,σ,h⟩ := o
  let r : Relabel P (Glue.pairing Q) := ⟨σ,h⟩
  obtain ⟨s,hs⟩ := hx T P h7 Q r
  exact ⟨canonical Q r,s,hs,he T P h7 Q r⟩

end CFMP7.Assembly

