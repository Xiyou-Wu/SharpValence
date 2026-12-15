import Lean_Code.Proofs.Quant.Kernel

namespace CFMPA.Quant.Physical
open Finset
noncomputable section

def paint (i : Fin 7) (j : ℕ) : Prop :=
  (1 ≤ i.val ∧ i.val ≤ 4 ∧ j = 3) ∨ (2 ≤ i.val ∧ i.val ≤ 5 ∧ j = 0)

def colored (i : Fin 7) (j : ℕ) : ℝ :=
  if (1 ≤ i.val ∧ i.val ≤ 4 ∧ j = 3) ∨ (2 ≤ i.val ∧ i.val ≤ 5 ∧ j = 0) then 0.028 else 0

def mixedCost (i : Fin 7) : ℝ :=
  let a := Style.radial i
  ∑ j ∈ range 4, ∑ k ∈ range 4,
    initial (some (false,i)) * a.rate j * colored i k * a.onRow true true j k

end
end CFMPA.Quant.Physical
