import Lean_Code.Proofs.Cover.Fiber
import Lean_Code.Foundations.Assembly.Original

namespace CFMPA.Cover
open CFMP7 CFMP7.Spec CFMP7.Realization

theorem realized {T : Type} [Fintype T] [Nonempty T] (P : Pairing T) (h : Seven P) :
    Realized (Q P) :=
  CFMP7.marked_full _ _ (orientable P) (seven P h)

end CFMPA.Cover
