import Lean_Code.Proofs.Global.Gradient
import Lean_Code.Proofs.Bridge

/-! R2, proposition 2.1, normalization. The normalized primitive determines
the unique function on ordinary lengths with Schläfli derivative and the
prescribed limit along the single regular ray. Identification with geometric
volume requires those two results for geometric volume itself. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Cell CFMP7.Spec CFMP7.Realization CFMPA.Hessian Set Filter Topology Real

def dualValue (v : ℝ) (x : Six) := (cov (2*v) x - evalAngle x x) / 2

def schlafli (x : Six) : Six →L[ℝ] ℝ :=
  (-(1/2) : ℝ) • ∑ i, x i • ((ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).comp
    (fderiv ℝ angle x))

theorem schlafli_apply (x h : Six) :
    schlafli x h = -(1/2) * ∑ i, x i * fderiv ℝ angle x h i := by
  simp [schlafli]

theorem dual_deriv (v : ℝ) (x : Six) (hx : x ∈ domain) :
    HasFDerivAt (dualValue v) (schlafli x) x := by
  let p := fun i : Fin 6 => (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ)
  let d := fderiv ℝ angle x
  have hh (i : Fin 6) : HasFDerivAt (fun y : Six => y i * angle y i)
      (x i • ((p i).comp d) + angle x i • p i) x :=
    (p i).hasFDerivAt.fun_mul ((p i).hasFDerivAt.comp x (block_diff _ hx.2).hasFDerivAt)
  have he := ((cov_deriv (2*v) x hx.1).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hh i))).const_smul ((1/2) : ℝ)
  convert he using 1
  · funext y
    simp only [dualValue,evalAngle,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  · ext h
    simp only [schlafli_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      angleForm_apply, p, d, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.sum_add_distrib, mul_comm (angle x _)]
    ring

theorem dual_cont (v : ℝ) : Continuous (dualValue v) := by
  exact ((cov_cont (2*v)).sub (continuous_finset_sum _ (fun i _ =>
    (continuous_apply i).mul (Local.continuous_angle i)))).div_const _

@[simp] theorem dual_zero (v : ℝ) : dualValue v 0 = v := by
  simp [dualValue,evalAngle]

theorem regular_germ : ∀ᶠ t : ℝ in 𝓝[>] 0, (fun _ : Fin 6 => t) ∈ domain := by
  let g := fun t : ℝ => Local.disc (fun _ => cosh t)
  have hc : Continuous g := by unfold g Local.disc Gram.delta; fun_prop
  have hp : 0 < g 0 := by norm_num [g,Local.disc,Gram.delta]
  filter_upwards [self_mem_nhdsWithin,
    ((hc.tendsto 0).eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with t ht he
  refine ⟨fun _ => ht, fun i => ?_⟩
  exact (Local.angle_iff_disc (x := fun _ => t) (fun _ => ht) i).mpr he

theorem normalized_unique (v : ℝ) (V : Six → ℝ)
    (hd : ∀ x ∈ domain, HasFDerivAt V (schlafli x) x)
    (hl : Tendsto (fun t => V (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v)) :
    EqOn V (dualValue v) domain := by
  have hf : DifferentiableOn ℝ V domain :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℝ (dualValue v) domain :=
    fun x hx => (dual_deriv v x hx).differentiableAt.differentiableWithinAt
  obtain ⟨a,ha⟩ := open_domain.exists_eq_add_of_fderiv_eq Local.ordinary_preconnected hf hg
    (fun x hx => (hd x hx).fderiv.trans (dual_deriv v x hx).fderiv.symm)
  have hc : Continuous (fun t : ℝ => dualValue v (fun _ => t) + a) :=
    ((dual_cont v).comp (continuous_pi (fun _ => continuous_id))).add continuous_const
  have he : v = dualValue v 0 + a :=
    tendsto_nhds_unique_of_eventuallyEq hl ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (regular_germ.mono fun _ h => ha h)
  rw [dual_zero] at he
  have hz : a = 0 := by linarith
  simpa [hz] using ha

variable {T : Type} (P : Pairing T) [Fintype T] [Fintype (Edge P)]

theorem energy_dual (v : ℝ) {L : Edge P → ℝ} (g : Equations P L) :
    energy P (cov (2*v)) L = 2 * ∑ t, dualValue v (pull P L t) := by
  apply energy_value P g.2
  intro t
  unfold dualValue evalAngle
  ring

theorem energy_normalized (v : ℝ) (V : Six → ℝ)
    (hd : ∀ x ∈ domain, HasFDerivAt V (schlafli x) x)
    (hl : Tendsto (fun t => V (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v))
    {L : Edge P → ℝ} (g : Geometry P L) :
    energy P (cov (2*v)) L = 2 * ∑ t, V (pull P L t) := by
  rw [energy_dual P v (geometry_equations P g)]
  obtain ⟨hp,h,_⟩ := g
  exact congrArg (fun a : ℝ => 2 * a) (Finset.sum_congr rfl fun t _ =>
    ((normalized_unique v V hd hl) (show pull P L t ∈ domain from
      ⟨fun _ => hp _, fun i => h.angles (t,i)⟩)).symm)

end CFMPA.Global
