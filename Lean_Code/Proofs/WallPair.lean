import Lean_Code.Proofs.Volume.Lateral
import Lean_Code.Proofs.Hessian.Flux

noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian CFMPA.Global Real
open scoped Matrix

def wallCost (x : Six) (hx : x ∈ domain) (v : Six) (w t : Wall) : ℝ :=
  let A := shape x hx.1
  √(discr x) / 2 * (normal A t ⬝ᵥ u A (gramD x v) w) * edgeTerm A pivot w t

theorem wall_ss (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx) (h : i ≠ j) :
    wallCost x hx v (.inl i) (.inl j) + wallCost x hx v (.inl j) (.inl i) =
      -(1/2) * (x (oppSlot i j) * fderiv ℝ angle x v (oppSlot i j)) := by
  let A := shape x hx.1
  have hn : (Sum.inl j : Wall) ∈ neighbors (.inl i) := neighbor_iff.mpr h
  have he := edgeTerm_exact x hx pivot (pivot_ok A) i j h
  have ht := side_side x hx v i j h
  dsimp only [wallCost] at *
  rw [← edgeTerm_symm (pivot_ok A) hn,← add_mul,← mul_add,ht,← he]
  ring

theorem wall_sc (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx) (h : i ≠ j) :
    wallCost x hx v (.inl i) (.inr j) + wallCost x hx v (.inr j) (.inl i) = 0 := by
  let A := shape x hx.1
  have hn : (Sum.inr j : Wall) ∈ neighbors (.inl i) := neighbor_iff.mpr h
  have ht := side_cut x hx v i j h
  dsimp only [wallCost] at *
  rw [← edgeTerm_symm (pivot_ok A) hn,← add_mul,← mul_add,ht,mul_zero,zero_mul]

end CFMPA.Density.Flux
