import Lean_Code.Interfaces.DiskFlow
import Lean_Code.Proofs.LengthBudget

/-! R2 1888–1910. Two cyclic families of radial displacements. -/
noncomputable section
namespace CFMPA.LengthBudget
open CFMPA.Cover CFMPA.Quant.Axis CFMP7 CFMP7.Spec CFMP7.Realization
open Finset
open scoped Classical
attribute [local instance] Flow.finite
variable {W : Type}

structure Double (F : Flow W) (d : ℕ) where
  hd : 7 ≤ d
  e : F.X 0 ≃ (Bool × Fin d)
  w : Bool → F.Mass
  pole : Bool → W
  terminal : Fin d → W
  ti : Function.Injective terminal
  ne : pole true ≠ pole false
  off : ∀ i, Off (pole true) (pole false) (terminal i)
  good : ∀ s, F.Good (w s) 0
  init : ∀ s x, w s 0 x = if (e x).1 = s then 1/(d:ℝ) else 0
  src : ∀ x, F.src 0 x = pole (e x).1
  dst : ∀ x, F.dst 0 x = terminal (e x).2

end CFMPA.LengthBudget

