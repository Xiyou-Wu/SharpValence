import Lean_Code.Proofs.Local.ClampFTC
import Lean_Code.Proofs.Distribution

/-! R2 qua:int. Recover the mixed integral including all coincident
coordinates by using right derivatives and removing a finite null set. -/
noncomputable section
namespace CFMPA.Volume
open Set Filter MeasureTheory Real Topology

theorem mixed_continuous {b : ℝ} (hb : b < 2) (i j : I) :
    ContinuousOn (Hessian.mixed i j) (Box baseZ b) := by
  intro x hx
  have h := angleZ_mem hb hx
  have ha : ContDiffAt ℝ 1 angleZ x := by
    apply contDiffAt_pi.mpr
    intro k
    have hu := (h k).2.trans (by linarith [pi_pos] : π/3 < π)
    exact (Real.contDiffAt_arccos (Real.arccos_lt_pi.mp hu).ne'
      (Real.arccos_pos.mp (h k).1).ne).comp
      (f := fun z : Six => cOf (z k)) x (by unfold cOf; fun_prop)
  have hi := contDiffAt_pi.mp ((Hessian.invLength_analytic h).contDiffAt.comp x ha) i
  have hs := sin_pos_of_pos_of_lt_pi (h i).1 ((h i).2.trans (by linarith [pi_pos]))
  have hr : ContDiffAt ℝ 1 (fun y : Six => y i / 2) x := by fun_prop
  have ht := (contDiffAt_pi.mp ha i).sin
  have hg : ContDiffAt ℝ 1 (G i) x := by
    exact hi.neg.mul (hr.div ht hs.ne')
  exact ((hg.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := (Pi.single j 1 : Six)))).continuousWithinAt

private theorem floor_deriv (c t : ℝ) :
    HasDerivWithinAt (fun s => max c s) (if c ≤ t then 1 else 0) (Ici t) t := by
  split_ifs with h
  · apply (hasDerivAt_id' t).hasDerivWithinAt.congr_of_eventuallyEq _ (max_eq_right h)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact max_eq_right (h.trans hs)
  · apply (hasDerivWithinAt_const t (Ici t) c).congr_of_eventuallyEq _ (max_eq_left (le_of_not_ge h))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with s hs
    exact max_eq_left (le_of_lt hs)

theorem mixed_ftc {x : Six} {a b : ℝ} (hx : x ∈ Box a b)
    (ha : baseZ ≤ a) (hb : b < 2) {t : ℝ} (ht : t ∈ Icc a b) :
    upperSum x t = ∫ s in a..t, mixedSum x s t := by
  let J := Finset.univ.filter fun i => t < x i
  let w := fun s => cut x s t
  let g := fun s => ∑ i ∈ J, G i (w s)
  let d := fun (s : ℝ) (j : I) => if cap x t j ≤ s then (1:ℝ) else 0
  let H := fun s => ∑ i ∈ J, ∑ j, Hessian.mixed i j (w s) * d s j
  have hw : MapsTo w (Icc a t) (Box baseZ b) := fun s hs k =>
    ⟨le_max_of_le_right (ha.trans hs.1),max_le (cap_mem hx ht.1 k).2 (hs.2.trans ht.2)⟩
  have hc : ContinuousOn w (Icc a t) := by unfold w cut; fun_prop
  have hg : ContinuousOn g (Icc a t) := continuousOn_finset_sum _ fun i _ =>
    (Hessian.DAlong_G hb i).1.comp hc hw
  have hd (s) (hs : s ∈ Ioo a t) : HasDerivWithinAt g (H s) (Ioi s) s := by
    exact (HasDerivWithinAt.fun_sum (u := J) fun i _ => (Hessian.DAlong_G hb i).2
      w s (d s) (hw (Ioo_subset_Icc_self hs)) (fun j => floor_deriv _ _)).Ioi_of_Ici
  have hi : IntervalIntegrable H volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    simp only [H,IntegrableOn]
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    have hi := (((mixed_continuous hb i j).comp hc hw).integrableOn_compact (μ := volume)
        isCompact_Icc).indicator (measurableSet_Ici (a := cap x t j))
    simpa only [indicator,mem_Ici,Function.comp_def,d,mul_ite,mul_one,mul_zero,IntegrableOn] using hi
  have he : (∫ s in a..t, mixedSum x s t) = ∫ s in a..t, H s := by
    apply intervalIntegral.integral_congr_ae
    have he : ∀ᵐ s ∂(volume : Measure ℝ), ∀ j, s ≠ x j :=
      ae_all_iff.mpr (fun j => ae_iff.mpr (by simp))
    have ht' : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := ae_iff.mpr (by simp)
    filter_upwards [he,ht'] with s hs hs' using fun hst => by
      rw [uIoc_of_le ht.1] at hst
      have hlt : s < t := hst.2.lt_of_ne hs'
      have ee (j) : cap x t j ≤ s ↔ x j < s := by
        simp only [cap,min_le_iff,not_le.mpr hlt,or_false,lt_iff_le_and_ne]
        simp [(hs j).symm]
      unfold mixedSum H
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_filter,d,ee,mul_ite,mul_one,mul_zero,w]
  rw [he,intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hg hd hi]
  have e₁ : w a = cap x t := funext fun j => max_eq_left (cap_mem hx ht.1 j).1
  have e₂ : w t = diag t := funext fun j => max_eq_right (min_le_right _ _)
  unfold g
  rw [e₁,e₂,← Finset.sum_sub_distrib]
  rfl

theorem qua_int (v : ℝ) {x : Six} {a b : ℝ} (hx : x ∈ Box a b)
    (ha : baseZ ≤ a) (hb : b < 2) :
    (∑ i, F v (diag (x i))) / 6 - F v x =
      ∫ t in a..b, ∫ s in a..t, mixedSum x s t := by
  rw [upper_ftc v hx ha hb]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ((hx 0).1.trans (hx 0).2)]
  exact fun _ ht => mixed_ftc hx ha hb ht
end CFMPA.Volume

namespace CFMPA.Volume
open CFMPA.Oct CFMPA.Density Set MeasureTheory

theorem qua_integral {β : Six} (h : Pos7 β) :
    let x := z ∘ β
    ∃ a b, x ∈ Box a b ∧ (∃ i, a = x i) ∧ (∃ j, b = x j) ∧
      2 * (angleVolume β - (∑ i, R (β i))/6) = (∫ t in a..b, upperSum x t) ∧
      (∫ t in a..b, upperSum x t) = ∫ t in a..b, ∫ s in a..t, mixedSum x s t := by
  intro x
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset I) x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset I) x Finset.univ_nonempty
  have hx : x ∈ Box (x i) (x j) := fun k => ⟨hi _ (Finset.mem_univ _),hj _ (Finset.mem_univ _)⟩
  have ha : baseZ ≤ x i := (z_box (show β i ∈ range7 from ⟨(h i).1.le,(h i).2⟩)).1
  have hb : x j < 2 := z_lt (h j).1 (h j).2
  refine ⟨_,_,hx,⟨i,rfl⟩,⟨j,rfl⟩,?_,(upper_ftc v8 hx ha hb).symm.trans (qua_int v8 hx ha hb)⟩
  have he (k : I) : R (β k) = -F v8 (diag (x k))/2 :=
    (regular_normalized v8 blockVolume blockVolume_deriv regular_limit (h k).1 (h k).2).symm
  rw [← upper_ftc v8 hx ha hb, ← (volume_at h).2.2]
  simp only [he,← Finset.sum_div,Finset.sum_neg_distrib]
  change 2 * (-F v8 x / 2 - _ / 6) = _
  ring

end CFMPA.Volume
