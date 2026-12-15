import Lean_Code.Proofs.Global.Rectangle
import Lean_Code.Proofs.Sharp.Triangle

/-! Convex primitive of the actual extended angles. Its constant at zero is
free until the hyperbolic volume normalization has been proved. -/
noncomputable section
namespace CFMPA.Global
open CFMP7.Cell Set Filter Topology

theorem form_cont : Continuous angleForm :=
  continuous_finset_sum _ (fun i _ => (Local.continuous_angle i).smul continuous_const)

theorem work_cont : Continuous (fun p : Six × Six => work p.1 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : Six × Six => fun t : ℝ => evalAngle (p.1 + t • p.2) p.2)
  unfold Function.uncurry evalAngle
  refine continuous_finset_sum _ fun i _ => ?_
  exact Continuous.mul (by fun_prop) ((Local.continuous_angle i).comp (by fun_prop))

def cov (b : ℝ) (x : Six) := work 1 (x - 1) - work 1 (0 - 1) + b

@[simp] theorem cov_zero (b : ℝ) : cov b 0 = b := by simp [cov]

theorem cov_cont (b : ℝ) : Continuous (cov b) := by
  exact ((work_cont.comp (show Continuous (fun x : Six => ((1 : Six), x - 1)) by fun_prop)).sub
    continuous_const).add continuous_const

theorem cov_diff (b : ℝ) {x y : Six} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    cov b y - cov b x = work x (y - x) := by
  unfold cov
  linarith only [Sharp.triangle rectangle 1 x y (fun _ => zero_lt_one) hx hy]

theorem pos_closure : closure {x : Six | ∀ i, 0 < x i} = orthant := by
  have h : {x : Six | ∀ i, 0 < x i} = Set.univ.pi (fun _ : Fin 6 => Ioi (0 : ℝ)) := by
    ext x; simp [Set.mem_pi]
  rw [h,closure_pi_set]
  ext x
  simp [closure_Ioi,orthant]
  rfl

theorem cov_support (b : ℝ) {x y : Six} (hx : x ∈ orthant) (hy : y ∈ orthant) :
    angleForm x (y-x) ≤ cov b y - cov b x := by
  let pos := {x : Six | ∀ i, 0 < x i}
  rw [← pos_closure] at hx hy
  refine closure_minimal (s := pos)
    (t := {a | angleForm a (y-a) ≤ cov b y - cov b a}) ?_
    (isClosed_le (form_cont.clm_apply (by fun_prop))
      (continuous_const.sub (cov_cont b))) hx
  intro a ha
  refine closure_minimal (s := pos)
    (t := {z | angleForm a (z-a) ≤ cov b z - cov b a}) ?_
    (isClosed_le (continuous_const.clm_apply (by fun_prop))
      ((cov_cont b).sub continuous_const)) hy
  intro z hz
  exact (work_lower ha hz).trans_eq (cov_diff b ha hz).symm

theorem cov_convex (b : ℝ) : ConvexOn ℝ orthant (cov b) := by
  have hc : Convex ℝ orthant := by
    intro x hx y hy a d ha hd _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hd (hy i))
  refine ⟨hc, ?_⟩
  intro x hx y hy a d ha hd had
  let z := a • x + d • y
  have hz : z ∈ orthant := hc hx hy ha hd had
  have h := add_le_add (mul_le_mul_of_nonneg_left (cov_support b hz hx) ha)
    (mul_le_mul_of_nonneg_left (cov_support b hz hy) hd)
  have he : a • (x-z) + d • (y-z) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,had,one_smul,sub_self]
  have h0 := congrArg (angleForm z) he
  rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at h0
  change cov b z ≤ a * cov b x + d * cov b y
  linarith only [h,h0,congrArg (fun u => u * cov b z) had]

theorem cov_deriv (b : ℝ) (x : Six) (hx : ∀ i, 0 < x i) :
    HasFDerivAt (cov b) (angleForm x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have ho : IsOpen {z : Six | ∀ i, 0 < z i} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have ha : Tendsto (fun h => x + h) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun h : Six => x + h)).tendsto 0
  have hb : ∀ᶠ h in 𝓝 (0 : Six), ‖angleForm (x+h) - angleForm x‖ < c := by
    have hh : Continuous (fun h : Six => ‖angleForm (x+h) - angleForm x‖) :=
      ((form_cont.comp (by fun_prop)).sub continuous_const).norm
    exact (hh.tendsto 0).eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [ha.eventually (ho.eventually_mem hx),hb] with h hh hnorm
  have hx' : x ∈ orthant := fun i => (hx i).le
  have hy : x + h ∈ orthant := fun i => (hh i).le
  have h1 := cov_support b hx' hy
  have h2 := cov_support b hy hx'
  rw [add_sub_cancel_left] at h1
  rw [show x - (x + h) = -h by abel,map_neg] at h2
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
  refine le_trans ?_ ((angleForm (x+h) - angleForm x).le_opNorm h |>.trans
    (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _)))
  refine le_trans ?_ (le_abs_self _)
  rw [ContinuousLinearMap.sub_apply]
  linarith

end CFMPA.Global
