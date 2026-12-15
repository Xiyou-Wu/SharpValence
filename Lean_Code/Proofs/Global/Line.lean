import Lean_Code.Proofs.Global.Energy
import Lean_Code.Proofs.Hessian.Positive
import Lean_Code.Proofs.Local.Connected
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Extend the ordinary Jacobian by zero. The diagonal entries along each
line are integrable by change of variables on the open ordinary set.
No differentiability at the discriminant is asserted. -/
noncomputable section
namespace CFMPA.Global
open CFMP7.Cell CFMPA.Hessian Set MeasureTheory Real
open scoped Classical

def evalAngle (x v : Six) := ∑ i, v i * angle x i

theorem eval_cont (v : Six) : Continuous (fun x => evalAngle x v) :=
  continuous_finset_sum _ (fun i _ => continuous_const.mul (Local.continuous_angle i))

def J (x v w : Six) := if x ∈ domain then ∑ i, v i * fderiv ℝ angle x w i else (0 : ℝ)

theorem J_meas (v w : Six) : Measurable (fun x => J x v w) := by
  have hc : ContinuousOn (fun x => ∑ i, v i * fderiv ℝ angle x w i) domain := by
    refine continuousOn_finset_sum _ fun i _ => continuousOn_const.mul ?_
    exact (continuous_apply i).comp_continuousOn (jacobian_cont.clm_apply continuousOn_const)
  exact hc.measurable_piecewise continuousOn_const open_domain.measurableSet

theorem J_symm (x v w : Six) : J x v w = J x w v := by
  unfold J
  split_ifs with h
  · exact jacobian_symm x h v w
  · rfl

theorem J_nonneg (x v : Six) : 0 ≤ J x v v := by
  by_cases hv : v = 0
  · simp [hv,J]
  unfold J
  split_ifs with h
  · exact (jacobian_positive_of_preconnected Local.ordinary_preconnected x h v hv).le
  · exact le_rfl

theorem J_bound (x v w : Six) : ‖J x v w‖ ≤ J x v v + J x w w := by
  have hp := J_nonneg x (v+w)
  have hm := J_nonneg x (v-w)
  have hz := add_nonneg (J_nonneg x v) (J_nonneg x w)
  have hs := J_symm x v w
  rw [Real.norm_eq_abs, abs_le]
  by_cases h : x ∈ domain
  · simp only [J, if_pos h, map_add, map_sub, Pi.add_apply, Pi.sub_apply, mul_add,
      add_mul, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at *
    constructor <;> linarith
  · simp [J, h]

theorem J_line_deriv (x v w : Six) {t : ℝ} (h : x + t • w ∈ domain) :
    HasDerivAt (fun u : ℝ => evalAngle (x + u • w) v) (J (x + t • w) v w) t := by
  rw [J, if_pos h]
  have hline : HasDerivAt (fun u : ℝ => x + u • w) w t := by
    simpa using (((hasDerivAt_id' t).smul_const w).const_add x)
  have hd := (block_diff _ h.2).hasFDerivAt.comp_hasDerivAt t hline
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hd i).const_mul (v i)

theorem eval_mono (x v : Six) : MonotoneOn (fun t : ℝ => evalAngle (x + t • v) v)
    {t | x + t • v ∈ domain} := by
  intro t ht u hu htu
  by_cases he : x + t • v = x + u • v
  · dsimp only; rw [he]
  have h := (Local.localStrict_of_derivative
    (ordinaryDerivative_of_preconnected Local.ordinary_preconnected))
      _ _ ht.1 hu.1 ht.2 he
  have hg : 0 < (t-u) * (evalAngle (x + t • v) v - evalAngle (x + u • v) v) := by
    unfold evalAngle
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact le_of_not_gt fun hgt => (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr htu) (sub_nonneg.mpr hgt.le)).not_gt hg

theorem J_line_integrable (x v : Six) :
    IntegrableOn (fun t : ℝ => J (x + t • v) v v) (Ioc 0 1) := by
  let f := fun t : ℝ => evalAngle (x + t • v) v
  let g := fun t : ℝ => J (x + t • v) v v
  let U := {t : ℝ | x + t • v ∈ domain}
  let s := Ioc (0 : ℝ) 1 ∩ U
  have hu : MeasurableSet U := (open_domain.preimage
    (show Continuous (fun t : ℝ => x + t • v) by fun_prop)).measurableSet
  have hs : MeasurableSet s := measurableSet_Ioc.inter hu
  have hd : ∀ t ∈ s, HasDerivWithinAt f (g t) s t :=
    fun t ht => (J_line_deriv x v v ht.2).hasDerivWithinAt
  have hf : Continuous f := (eval_cont v).comp (by fun_prop)
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (f '' s) :=
    (continuousOn_const.integrableOn_compact ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hf)).mono_set
      (image_mono (fun _ ht => Ioc_subset_Icc_self ht.1))
  have hg : IntegrableOn g s := by
    simpa using (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      hs hd ((eval_mono x v).mono inter_subset_right) (fun _ => (1 : ℝ))).mp hi
  have hz : IntegrableOn g (Ioc 0 1 \ U) := by
    refine (integrableOn_zero (μ := volume)).congr_fun ?_ (measurableSet_Ioc.diff hu)
    intro t ht
    simp only [g,J,if_neg (show x + t • v ∉ domain from ht.2)]
  exact (hg.union hz).mono_set fun t ht => by
    by_cases h : t ∈ U
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr ⟨ht,h⟩

def work (x v : Six) := ∫ t : ℝ in (0 : ℝ)..1, evalAngle (x + t • v) v

def RectangleRule : Prop :=
  ∀ x v w : Six, (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    ∀ i, 0 < (x + s • v + t • w) i) →
    work x v + work (x + v) w = work x w + work (x + w) v

end CFMPA.Global
