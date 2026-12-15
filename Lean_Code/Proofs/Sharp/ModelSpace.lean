import Lean_Code.Proofs.Sharp.Develop
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-! The spatial coordinates identify the continuation model with ℝ³. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

def spatial : H ≃ₜ Space where
  toFun x i := x.val i.succ
  invFun v := ⟨![Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2), v 0, v 1, v 2],by
    constructor
    · simp [lorentz,← sq,Real.sq_sqrt (show 0 ≤ 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 by positivity)]
      <;> ring
    · exact Real.sqrt_pos.mpr (by positivity)⟩
  left_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · have h := x.property.1
      unfold lorentz at h
      change Real.sqrt (1 + x.val 1 ^ 2 + x.val 2 ^ 2 + x.val 3 ^ 2) = x.val 0
      rw [show 1 + x.val 1 ^ 2 + x.val 2 ^ 2 + x.val 3 ^ 2 = x.val 0 ^ 2 by linarith,
        Real.sqrt_sq x.property.2.le]
    all_goals rfl
  right_inv v := funext fun i => by fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

theorem model_loc : LocPathConnectedSpace Model :=
  (spatial.symm.trans identifyHomeo).isQuotientMap.locPathConnectedSpace

theorem model_simple : SimplyConnectedSpace Model := by
  letI : ContractibleSpace Model :=
    (spatial.symm.trans identifyHomeo).contractibleSpace_iff.mp inferInstance
  exact SimplyConnectedSpace.ofContractible _

end CFMPA.Development
