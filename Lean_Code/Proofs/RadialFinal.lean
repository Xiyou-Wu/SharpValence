import Lean_Code.Proofs.RadialGroups
import Lean_Code.Proofs.Cover.RadialIdentity
import Lean_Code.Proofs.Quant.ColoredBudget

/-! R2 L1260–1276. The actual three splitting kernels provide the
matched partitions for the seven-terminal annulus bound. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Quant
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q}
variable (a : w.Address V)

theorem grouped : (F a).Grouped 0.060 (0.46*0.060) Rstar Mstar :=
  groups a ⟨first_iff a,combined a,colored_eq a⟩ (mixed_budget false)

end CFMPA.Radial
