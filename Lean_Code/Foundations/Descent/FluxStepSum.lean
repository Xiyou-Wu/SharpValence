import Lean_Code.Foundations.Descent.FluxStepPlane

namespace CFMP7.Descent.LogDisk
open Real Set Metric MeasureTheory
noncomputable section

def jumpH (c : ℂ) (r : ℝ) (u : ℂ → ℝ) :=
  roll (c.arg-π) (chord (phase c r) (u ∘ rim c r))

def jumpV (c : ℂ) (r : ℝ) (v : ℂ → ℝ) :=
  chord (transverse c r) (fun a => v (rim c r (a+π/2)))

theorem rotated_period (c : ℂ) (r : ℝ) (v : ℂ → ℝ) :
    Function.Periodic (fun a => v (rim c r (a+π/2))) (2*π) := by
  intro a
  dsimp only
  rw [add_right_comm a (2*π),rim_period]

variable {I : Type} {L M : ℝ} {c d : I → ℂ} {r s : I → ℝ} {u v : ℂ → ℝ}

theorem Carpet.disk_flux (hc : Carpet L c r) (i : I)
    (hu : Continuous (u ∘ rim (c i) (ratio c r i)))
    (hv : Continuous (v ∘ rim (c i) (ratio c r i))) :
    flux (ratio c r i) (u ∘ rim (c i) (ratio c r i)) (v ∘ rim (c i) (ratio c r i)) =
      (∫ t in (0:ℝ)..2*π, jumpH (c i) (ratio c r i) u t) +
      (∫ t in -L..0, jumpV (c i) (ratio c r i) v t) := by
  let q := ratio c r i
  have hg := hc.good i
  have ha := hg.sweepH (c i)
  have hb := hg.sweepV (c i)
  have rot : Continuous (fun a => v (rim (c i) q (a+π/2))) :=
    hv.comp (continuous_id.add continuous_const)
  rw [jumpH,jumpV,roll_integral,ha.chord_integral hu ((rim_period _ _).comp u)
      (phase_mem _ _ _).1 (phase_mem _ _ _).2,
    hb.chord_integral rot (rotated_period _ _ v) (hc.transverse_mem i _).1 (hc.transverse_mem i _).2]
  let F (x : ℝ) := R q x * sin x * v (rim (c i) q x)
  have per : Function.Periodic F (2*π) := by
    intro x; unfold F; rw [rim_period]; simp [R,D]
  have shifted : (∫ x in (0:ℝ)..2*π, F (x+π/2)) = ∫ x in (0:ℝ)..2*π, F x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
      per.intervalIntegral_add_eq _ 0,zero_add]
  rw [shifted,← intervalIntegral.integral_add (g := F)
    (f := fun x => R (ratio c r i) x * cos x * (u ∘ rim (c i) (ratio c r i)) x)
    ((ha.cont.mul hu).intervalIntegrable _ _)
    (((hg.contR.mul continuous_sin).mul hv).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro a _
  dsimp only [normal,F,q,Function.comp_apply,Pi.add_apply]
  ring

variable [Countable I]

theorem Carpet.flux_sum (hc : Carpet L c r) (hd : Carpet M d s)
    (him : ∀ i, Image (ratio c r i) (ratio d s i) (u ∘ rim (c i) (ratio c r i))
      (v ∘ rim (c i) (ratio c r i)))
    {S T : Set (ℝ × ℝ)} (hs : volume S = 0) (ht : volume T = 0)
    (hH : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)),
      LineTrace (fun i => jumpH (c i) (ratio c r i) u t) (M-L) {y | (t,y) ∈ S})
    (hV : ∀ᵐ t ∂volume.restrict (Ioc (-L) 0),
      LineTrace (fun i => jumpV (c i) (ratio c r i) v t) 0 {y | (t,y) ∈ T}) :
    HasSum (fun i => flux (ratio c r i) (u ∘ rim (c i) (ratio c r i))
      (v ∘ rim (c i) (ratio c r i))) (2*π*(M-L)) := by
  have hA := integrate_traces (w := fun i => jumpH (c i) (ratio c r i) u)
    two_pi_pos.le hs hH (fun i => roll_integrable _ (((hc.good i).sweepH (c i)).chord_cont
      (him i).hor ((rim_period _ _).comp u)))
  have hB (i) : Continuous (fun a => v (rim (c i) (ratio c r i) (a+π/2))) :=
    (him i).ver.comp (continuous_id.add continuous_const)
  have hC := integrate_traces (w := fun i => jumpV (c i) (ratio c r i) v)
    (neg_nonpos.mpr hc.pos.le) ht hV (fun i => (((hc.good i).sweepV (c i)).chord_cont
      (hB i) (rotated_period _ _ v)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hh : Summable fun i => ∫ t in Ioc 0 (2*π), ‖jumpH (c i) (ratio c r i) u t‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (hc.mixed_sum hd)
    let f := chord (phase (c i) (ratio c r i)) (u ∘ rim (c i) (ratio c r i))
    have he := roll_integral ((c i).arg-π) (fun t => ‖f t‖)
    rw [intervalIntegral.integral_of_le two_pi_pos.le,intervalIntegral.integral_of_le
      (by linarith [pi_pos] : (c i).arg-π ≤ (c i).arg-π + 2*π)] at he
    refine he.trans_le (((hc.good i).sweepH (c i)).chord_bound (him i).hor
      ((rim_period _ _).comp u) (phase_mem _ _ _).1 (phase_mem _ _ _).2 ?_
      (fun x y => ((him i).oscillation (hc.area_le i) (hd.area_le i) x y).1))
    unfold phase
    linarith [(le_abs_self _).trans ((hc.good i).spanY (hc.area_le i) (π/2) (-(π/2)))]
  have hv : Summable fun i => ∫ t in Ioc (-L) 0, ‖jumpV (c i) (ratio c r i) v t‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (hc.mixed_sum hd)
    refine ((hc.good i).sweepV (c i)).chord_bound (hB i) (rotated_period _ _ v)
      (hc.transverse_mem i _).1 (hc.transverse_mem i _).2 ?_
      (fun x y => ((him i).oscillation (hc.area_le i) (hd.area_le i) (x+π/2) (y+π/2)).2)
    unfold transverse axial
    linarith [(le_abs_self _).trans ((hc.good i).spanX (hc.area_le i) (-(π/2)+π/2) (π/2+π/2))]
  simp_rw [fun i => hc.disk_flux i (him i).hor (him i).ver]
  simpa only [sub_zero,mul_zero,add_zero] using (hA hh).add (hC hv)

end
end CFMP7.Descent.LogDisk
