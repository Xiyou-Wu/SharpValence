import Lean_Code.Foundations.Flow.Selection
import Lean_Code.Foundations.Flow.Evolution

namespace CFMP7.Flow
open CFMP7.Ball

/-- Missing combinatorial construction, with one-layer rather than
    terminal requirements. The invariant must hold on the initial seed. -/
def AvailableLayers : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Ball.Complex V),
    Qualified D → ∀ t ∈ D.blocks, ∀ a : Pair, Inside D t a.1 →
    ∃ (f : Split V) (b c : Fin 4 → Bool) (P : Batch V → List Edge → Prop),
      SeedOK D (axes t a) f ∧
      P (first D (axes t a) f) (doubleSeed b c) ∧ Advances D (axes t a) f P

theorem routing_of_layers (h : AvailableLayers) {V : Type} [Fintype V] [DecidableEq V]
    {D : Ball.Complex V} (hq : Qualified D) {t : Tet V} (ht : t ∈ D.blocks) :
    Routing D t := by
  apply routing_of_run
  intro a ha
  obtain ⟨_,_,_,_,hs,hi,hstep⟩ := h V D hq t ht a ha
  exact run_of_layers hs hi hstep

end CFMP7.Flow
