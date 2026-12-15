import Lean_Code.Proofs.RadialBudget
import Lean_Code.Proofs.Quant.Budgets
import Lean_Code.Proofs.Cover.RadialFirst

/-! R2 L1260–1276. Supply the actual partition and mass caps to the
annulus argument for the three splitting kernels. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover CFMPA.Quant Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q}
variable (a : w.Address V)

theorem groups (A : Accounts a (F a))
    (mix : ∀ N, 4*(∑ n ∈ range N, ∑ c, group n (side false (n+1)) c *
      group n (tint false (n+1)) c) ≤ Mstar) :
    (F a).Grouped 0.060 (0.46*0.060) Rstar Mstar := by
  refine ⟨by norm_num,tip_inj a,enter_zero a,leave_zero a,A.first_cap,
    Later,region a,shareAt,?_,A.other,A.matched,later_cap,A.squares (radial_budget false),
    tint_bound mix⟩
  intro v
  by_cases hv : v ∈ (F a).level
  · exact .inl hv
  exact .inr (cover_later a v (fun h => hv ((first_iff a v).mpr h)))

end CFMPA.Radial
