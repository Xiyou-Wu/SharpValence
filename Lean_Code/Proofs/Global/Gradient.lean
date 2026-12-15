import Lean_Code.Proofs.Global.Potential
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! R2, equation (energy), including the derivative on the closed orthant. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Cell CFMP7.Spec CFMP7.Realization Set Filter Topology Real

variable {T : Type} (P : Pairing T) [Fintype T]
open scoped Classical

def theta (L : Edge P → ℝ) (e : Edge P) :=
  ∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s

theorem theta_cont (e : Edge P) : Continuous (fun L => theta P L e) := by
  unfold theta
  apply continuous_finset_sum
  rintro ⟨t,i⟩ _
  simp only [← local_angle]
  exact (Local.continuous_angle i).comp
    (show Continuous (fun L => pull P L t) from continuous_pi fun _ => continuous_apply _)

theorem theta_zero (L : Edge P → ℝ) (e : Edge P) (h : L e = 0) : theta P L e = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨t,i⟩ hs
  have he : read P (t,i) = e := (Finset.mem_filter.mp hs).2
  have hr : ∀ j, Slot.perm (Flags.pick j) 0 = j := by decide
  unfold dihedral localSix
  simp only [Function.comp_apply, hr i, he, h, Real.cosh_zero]
  exact Gram.angle_zero _ _ _ _ _ (Local.cosh_ge _) (Local.cosh_ge _)
    (Local.cosh_ge _) (Local.cosh_ge _)

variable [Fintype (Edge P)]

def force (L : Edge P → ℝ) : (Edge P → ℝ) →L[ℝ] ℝ :=
  ∑ e, (theta P L e - 2*π) • (ContinuousLinearMap.proj e : (Edge P → ℝ) →L[ℝ] ℝ)

theorem force_apply (L V : Edge P → ℝ) :
    force P L V = ∑ e, (theta P L e - 2*π) * V e := by
  simp [force,ContinuousLinearMap.sum_apply]

theorem force_cont : Continuous (force P) :=
  continuous_finset_sum _ fun e _ => ((theta_cont P e).sub continuous_const).smul continuous_const

theorem energy_cont (b : ℝ) : Continuous (energy P (cov b)) := by
  unfold energy
  refine Continuous.sub (continuous_finset_sum _ fun t _ => ?_) (by fun_prop)
  exact (cov_cont b).comp
    (show Continuous (fun L => pull P L t) from continuous_pi fun _ => continuous_apply _)

theorem energy_support (b : ℝ) {L K : Edge P → ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) :
    force P L (K-L) ≤ energy P (cov b) K - energy P (cov b) L := by
  have hs : (∑ t, angleForm (pull P L t) (pull P (K - L) t)) ≤
      ∑ t, (cov b (pull P K t) - cov b (pull P L t)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    exact cov_support b (x := pull P L t) (y := pull P K t)
      (fun i => hL _) (fun i => hK _)
  rw [form_total P, Finset.sum_sub_distrib] at hs
  rw [force_apply,energy,energy]
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum, theta,
    mul_comm (∑ s ∈ _, _ : ℝ) ((K-L) _)]
  rw [show (∑ e, (K-L) e) = (∑ e, K e) - ∑ e, L e from Finset.sum_sub_distrib K L]
  linarith

theorem energy_deriv_within (b : ℝ) (L : Edge P → ℝ) (hL : 0 ≤ L) :
    HasFDerivWithinAt (energy P (cov b)) (force P L) (Ici 0) L := by
  rw [HasFDerivWithinAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hh : Continuous (fun y => ‖force P y - force P L‖) :=
    ((force_cont P).sub continuous_const).norm
  have hb : ∀ᶠ y in 𝓝 L, ‖force P y - force P L‖ < c :=
    (hh.tendsto L).eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with K hK hnorm
  have h1 := energy_support P b hL hK
  have h2 := energy_support P b hK hL
  rw [← neg_sub K L,map_neg] at h2
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
  refine le_trans ?_ ((force P K - force P L).le_opNorm (K-L) |>.trans
    (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _)))
  refine le_trans ?_ (le_abs_self _)
  rw [ContinuousLinearMap.sub_apply]
  linarith

theorem energy_deriv (b : ℝ) (L : Edge P → ℝ) (hL : ∀ e, 0 < L e) :
    HasFDerivAt (energy P (cov b)) (force P L) L := by
  have ho : IsOpen {z : Edge P → ℝ | ∀ i, 0 < z i} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact (energy_deriv_within P b L (fun i => (hL i).le)).hasFDerivAt
    (mem_of_superset (ho.mem_nhds hL) (fun _ hz i => (hz i).le))

theorem energy_minimum (b : ℝ) (L : Edge P → ℝ)
    (hL : ∀ e, 0 < L e) (he : ∀ e, theta P L e = 2 * π) :
    IsMinOn (energy P (cov b)) (Ici 0) L :=
  fun K hK => energy_min P (cov_convex b) (cov_deriv b) hL he K hK

end CFMPA.Global
