import Lean_Code.Proofs.Physical
import Lean_Code.Proofs.Global.Gradient

/-! R2 L279–284. The Hessian along an arbitrary edge-length variation
is a sum with repetitions of the local forms. The minimizer is strict
on the entire closed orthant, even on its boundary. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Cell CFMPA.Hessian Set Filter Topology Real
variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

def hess (x v : Cell.Six) := ∑ i, v i * fderiv ℝ angle x v i

theorem hess_positive {L : Edge P → ℝ} (g : Geometry P L) {V : Edge P → ℝ}
    (hV : V ≠ 0) : 0 < ∑ t, hess (pull P L t) (pull P V t) := by
  obtain ⟨hl,hh,_⟩ := g
  have H (t) (hv : pull P V t ≠ 0) := jacobian_positive_of_preconnected
    Local.ordinary_preconnected (pull P L t) ⟨fun _ => hl _,fun i => hh.angles (t,i)⟩ _ hv
  refine Finset.sum_pos' (fun t _ => ?_) ?_
  · by_cases hv : pull P V t = 0
    · simp [hv,hess]
    exact (H t hv).le
  obtain ⟨e,he⟩ := Function.ne_iff.mp hV
  obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
  exact ⟨t,Finset.mem_univ _,H t fun ez => he (congrFun ez i)⟩

theorem variation_force {L : Edge P → ℝ} (g : Geometry P L) (V : Edge P → ℝ) :
    HasDerivAt (fun r : ℝ => force P (L + r • V) V)
      (∑ t, hess (pull P L t) (pull P V t)) 0 := by
  obtain ⟨hl,hh,_⟩ := g
  have H (t : T) : HasDerivAt (fun r : ℝ => angleForm (pull P (L + r • V) t) (pull P V t))
      (hess (pull P L t) (pull P V t)) 0 := by
    have d := (block_diff (pull P L t) (fun i => hh.angles (t,i))).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_deriv (pull P L t) (pull P V t)) (by simp)
    simp only [angleForm_apply]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp d i).const_mul (pull P V t i)
  have he (r : ℝ) : force P (L + r • V) V =
      (∑ t, angleForm (pull P (L + r • V) t) (pull P V t)) - 2*π * ∑ e, V e := by
    rw [form_total,force_apply]
    simp only [theta,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,mul_comm (V _)]
  simp_rw [he]
  exact (HasDerivAt.fun_sum fun t _ => H t).sub_const _

theorem energy_hessian (b : ℝ) {L : Edge P → ℝ} (g : Geometry P L) {V : Edge P → ℝ}
    (hV : V ≠ 0) :
    deriv (fun r : ℝ => fderiv ℝ (energy P (cov b)) (L + r • V) V) 0 =
      ∑ t, hess (pull P L t) (pull P V t) ∧
    0 < ∑ t, hess (pull P L t) (pull P V t) := by
  refine ⟨HasDerivAt.deriv ((variation_force P g V).congr_of_eventuallyEq ?_),hess_positive P g hV⟩
  have ho : IsOpen {z : Edge P → ℝ | ∀ i, 0 < z i} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have ht : Continuous (fun r : ℝ => L + r • V) := by fun_prop
  filter_upwards [(ht.tendsto 0).eventually (ho.mem_nhds (by simpa using g.1))] with r hr
  rw [(energy_deriv P b _ hr).fderiv]

theorem strict_min (b : ℝ) {L : Edge P → ℝ} (g : Geometry P L)
    {K : Edge P → ℝ} (hk : 0 ≤ K) (hne : K ≠ L) :
    energy P (cov b) L < energy P (cov b) K := by
  let V := K-L
  let f (r : ℝ) := force P (L + r • V) V
  have hl := geometry_equations P g
  have hz : f 0 = 0 := by simp [f,force_apply,theta,hl.2]
  have hv : V ≠ 0 := sub_ne_zero.mpr hne
  have H := variation_force P g V
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < slope f 0 r :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp H).2.eventually (Ioi_mem_nhds (hess_positive P g hv))
  obtain ⟨r,hr,hf⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and ht).exists
  rw [slope_def_field,hz,sub_zero,sub_zero] at hf
  have hf' : 0 < f r := (div_pos_iff_of_pos_right hr.1).mp hf
  have hy : 0 ≤ L + r • V := by
    intro e
    change 0 ≤ L e + r * (K e - L e)
    nlinarith [hl.1 e,show 0 ≤ K e from hk e,hr.1,hr.2]
  have hh := energy_support P b hy hk
  rw [show K - (L + r • V) = (1-r) • V by unfold V;module,map_smul,smul_eq_mul] at hh
  have hh' : 0 < energy P (cov b) K - energy P (cov b) (L + r • V) :=
    (mul_pos (sub_pos.mpr hr.2) hf').trans_le hh
  exact (energy_minimum P b L hl.1 hl.2 hy).trans_lt (sub_pos.mp hh')

end CFMPA.Global
