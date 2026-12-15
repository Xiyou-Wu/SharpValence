import CFMPA.Cover.NoFlip
import CFMPA.Descent.Existence
import CFMPA.Global.Unique
import CFMPA.Hessian.Positive
import CFMPA.Local.Connected
import Review.Ends

/-! R2 Theorem 1.1 on finite labelled face pairings with trivial edge
return. The gluing may be nonorientable. No regularity of another solution
is needed. The uniqueness clause also proves the first assertion of 2.1. -/
namespace CFMPA
open CFMP7 CFMP7.Spec CFMP7.Realization

theorem ordinary_derivative : Local.OrdinaryDerivative :=
  Hessian.ordinaryDerivative_of_preconnected Local.ordinary_preconnected

theorem local_strict : Global.LocalStrict :=
  Local.localStrict_of_derivative ordinary_derivative

variable {T : Type} [Fintype T] (P : Pairing T)

theorem rigidity {L K : Spec.Edge P → ℝ} (g : Geometry P L) (e : Equations P K) :
    K = L := (Global.geometry_unique local_strict g e).symm

theorem closed_unique {X Y : Spec.Edge P → ℝ} (h : Closed P X) (k : Closed P Y) :
    X = Y := Global.closed_unique local_strict h k

theorem realization [Nonempty T] (h : Review.NoReturn P) (d : Seven P) :
    Realized P := by
  have hf := Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp h)
  exact Descent.realized P hf d (closed_unique (Cover.Q P))

theorem main [Nonempty T] (h : Review.NoReturn P) (d : Seven P) :
    ∃ L, Geometry P L ∧ ∀ K, Equations P K → K = L := by
  obtain ⟨L,g⟩ := (realized_iff_geometry P).mp (realization P h d)
  exact ⟨L,g,fun _ e => rigidity P g e⟩

theorem unique_geometry [Nonempty T] (h : Review.NoReturn P) (d : Seven P) :
    ∃! L, Geometry P L := by
  obtain ⟨L,g,u⟩ := main P h d
  exact ⟨L,g,fun K e => u K (geometry_equations P e)⟩

end CFMPA
