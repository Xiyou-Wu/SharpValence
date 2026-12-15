import Lean_Code.Proofs.Hessian.Origin
import Lean_Code.Proofs.Propagation
import Lean_Code.Proofs.Global.Rigidity
import Lean_Code.Proofs.Local.Segment

/-! Strict positivity for the genuine (unbounded) length-to-angle map. -/
noncomputable section
namespace CFMPA.Hessian
open CFMP7 CFMP7.Cell CFMPA.Global Real Set Filter Topology

theorem jacobian_injective (L : Six) (h : L ∈ domain) :
    Function.Injective (fderiv ℝ angle L) :=
  jacobian_inj_of_recovery recover (fun x hx => recover_block x hx.1 hx.2)
    (fun x hx => recover_diff x hx.1 hx.2) L h

theorem jacobian_positive_of_preconnected (hc : IsPreconnected domain) :
    ∀ L ∈ domain, ∀ v, v ≠ 0 → 0 < ∑ i, v i * fderiv ℝ angle L v i :=
  propagate domain hc (fderiv ℝ angle) jacobian_cont jacobian_symm jacobian_injective
    (positive_start_of_open positive_open)

theorem ordinaryDerivative_of_preconnected (hc : IsPreconnected domain) :
    CFMPA.Local.OrdinaryDerivative := by
  intro L v hp ha hv
  refine ⟨_, jacobian_positive_of_preconnected hc L ⟨hp,ha⟩ v hv, ?_⟩
  have hh := (block_diff L ha).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_deriv L v) (by simp)
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hh i).const_mul (v i)

end CFMPA.Hessian
