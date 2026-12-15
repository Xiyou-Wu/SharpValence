import Lean_Code.Foundations.Combinatorics.ReadRing
import Lean_Code.Foundations.Winding.ConeDisjoint

/-! No independent angular hypothesis is needed to pass from the growing
    finite subcomplexes to the canonical exhaustion. -/
noncomputable section
namespace CFMP7.Combinatorics
open Assembly

theorem Growing.sectors_full {T : Type} [Fintype T] {P : Realization.Pairing T}
    {Q : Flags.Pairing T} {r : Relabel P (Glue.pairing Q)} (g : Growing r) :
    (canonical Q r).up.Sectors g.exhaustion :=
  g.sectors Winding.cones_disjoint

def WindowsExist : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
    Spec.Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
    Nonempty (Growing r)

theorem exhausts_of_windows (h : WindowsExist) : Exhausts := by
  intro T _ _ P h7 Q r
  obtain ⟨g⟩ := h T P h7 Q r
  exact ⟨g.exhaustion,g.sectors_full⟩

end CFMP7.Combinatorics

