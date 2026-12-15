import Lean_Code.Proofs.Descent.Double
import Lean_Code.Proofs.Cover.Existence

namespace CFMPA.Descent
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Cover
variable {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)

theorem realized (h : NoFlip P) (d : Seven P)
    (unique : ∀ {X Y}, Closed (Q P) X → Closed (Q P) Y → X = Y) :
    Realized P := by
  obtain ⟨_,s,_⟩ := Cover.realized P d
  exact realized_of_invariant P h s (unique (deck_closed P h s) s)

end CFMPA.Descent
