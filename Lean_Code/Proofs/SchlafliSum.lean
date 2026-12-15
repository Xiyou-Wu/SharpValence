import Lean_Code.Proofs.WallPair
import Lean_Code.Proofs.Descent.PlaneFlux
import Lean_Code.Proofs.Volume.WallSum

noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian CFMPA.Global Real

theorem variation_eq (x : Six) (hx : x ∈ domain) (v : Six) :
    let A := shape x hx.1
    let D := gramD x v
    (∑ w, integral A (normal A w) (pivot w)
      (fun p => density A p * form A (u A D w) (point p))) = schlafli x v := by
  dsimp only
  trans ∑ w, ∑ t ∈ neighbors w, wallCost x hx v w t
  · exact Finset.sum_congr rfl fun w _ => single_face x hx v w
  rw [schlafli_apply, Finset.mul_sum]
  exact wallSum (wallCost x hx v) _ (wall_ss x hx v) (wall_sc x hx v)

end CFMPA.Density.Flux
