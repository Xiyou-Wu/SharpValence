import Lean_Code.Proofs.Volume.Regular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! R2 §9. Envelopes of the cone-angle energies. No differentiability
of the solution branch is required. -/
noncomputable section
namespace CFMPA.Series
open CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open Set Filter Topology Real

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

def along (v : ℝ) (l : ℝ → Edge P → ℝ) (t : ℝ) :=
  energy P (cov (2*v)) (l t)/2 + (π - π*t) * (∑ e, l t e)

def Branch (l : ℝ → Edge P → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, (0 ≤ l t) ∧ ∀ e, theta P (l t) e = 2*π*t

variable (v : ℝ) (l : ℝ → Edge P → ℝ)

theorem upper (h : Branch P l) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    along P v l t - along P v l s ≤ (t-s) * (-π * ∑ e, l s e) := by
  have he := energy_support P (2*v) (h t ht).1 (h s hs).1
  rw [force_apply] at he
  simp only [(h t ht).2,Pi.sub_apply,← Finset.mul_sum,Finset.sum_sub_distrib] at he
  unfold along
  linarith only [he]

theorem deriv (h : Branch P l) (hc : ∀ e, ContinuousOn (fun t => l t e) (Icc 0 1))
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (along P v l) (-π * ∑ e, l s e) (Icc 0 1) s := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc'
  let a := fun t => -π * ∑ e, l t e
  have ha : ContinuousOn a (Icc 0 1) := continuousOn_const.mul
    (continuousOn_finset_sum _ (fun e _ => hc e))
  have hb : ∀ᶠ t in 𝓝[Icc 0 1] s, ‖a s - a t‖ < c :=
    ((continuousWithinAt_const.sub (ha s hs)).norm).eventually
      (gt_mem_nhds (by simpa using hc'))
  filter_upwards [self_mem_nhdsWithin,hb] with t ht he
  have h1 := upper P v l h hs ht
  have h2 := upper P v l h ht hs
  rw [smul_eq_mul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))
  rw [← norm_mul,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  unfold a
  linarith only [h2]

theorem integrate (h : Branch P l) (hc : ∀ e, ContinuousOn (fun t => l t e) (Icc 0 1))
    (h0 : l 0 = 0) :
    π * (∑ e, ∫ t : ℝ in (0:ℝ)..1, l t e) =
      Fintype.card T * v - energy P (cov (2*v)) (l 1)/2 := by
  have hint (e) : IntervalIntegrable (fun t => l t e) MeasureTheory.volume 0 1 :=
    (hc e).intervalIntegrable_of_Icc zero_le_one
  have hf : ContinuousOn (fun t => -π * ∑ e, l t e) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_finset_sum _ (fun e _ => hc e))
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := along P v l) (f' := fun t => -π * ∑ e, l t e)
    (fun s hs => (deriv P v l h hc s hs).continuousWithinAt)
    (fun s hs => (deriv P v l h hc s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)) (hf.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finset_sum
    (f := fun e t => l t e) (fun e _ => hint e)] at H
  have hz : energy P (cov (2*v)) 0 = Fintype.card T * (2*v) := by
    have hu (t : T) : pull P 0 t = 0 := rfl
    simp [energy,hu]
  simp only [along,h0,hz,Pi.zero_apply,Finset.sum_const_zero,mul_zero,add_zero,
    mul_one,sub_self,zero_mul] at H
  linarith only [H]

end CFMPA.Series
