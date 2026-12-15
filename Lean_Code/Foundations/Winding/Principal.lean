import Lean_Code.Foundations.Winding.Lift

/-! R1 169–191 and 223–267. Homotopy of marked paths and shrinkage of endpoint disks. -/
namespace CFMP7.Winding
open Real
open scoped unitInterval
noncomputable section

/-- An orientation-preserving deformation of the normalized ray paths of the six arcs.
The initial calibration is required of individual paths; the real sum and interchange
are derived, including through crossings of the branch cut. -/
structure IdealMovie where
  path : Fin 3 → Bool → I × I → ℂ
  continuous : ∀ i b, Continuous (path i b)
  nonzero : ∀ i b p, path i b p ≠ 0
  calibrate : ∀ i b, variation (fun s => path i b (0, s)) = -π / 3
  ratio : Fin 3 → I → ℂ
  cross : ∀ i b t, path i b (t,1) / path i b (t,0) = ratio i t
  product : ∀ t, ratio 0 t * ratio 1 t * ratio 2 t = -1
  adjacent : ratio 0 1 * ratio 1 1 = ratio 0 1 - 1
  upper : ∀ i, 0 ≤ (ratio i 1).im

namespace IdealMovie
variable (M : IdealMovie)

def delta (i : Fin 3) (b : Bool) (t : I) := variation fun s => M.path i b (t, s)

theorem angle (i : Fin 3) (b : Bool) (t : I) :
    (M.delta i b t : Angle) = ((M.ratio i t).arg : Angle) := by
  have hc : Continuous (fun s => M.path i b (t, s)) :=
    (M.continuous i b).comp (continuous_const.prodMk continuous_id)
  unfold delta
  rw [← M.cross i b t, variation_angle hc (fun _ => M.nonzero i b _),
    Complex.arg_div_coe_angle (M.nonzero i b _) (M.nonzero i b _)]

theorem continuous_delta (i : Fin 3) (b : Bool) : Continuous (M.delta i b) :=
  continuous_variation (M.continuous i b) (M.nonzero i b)

theorem swap (i : Fin 3) : M.delta i true = M.delta i false :=
  lifted_swap (M.continuous_delta i true) (M.continuous_delta i false)
    (fun t => (M.angle i true t).trans (M.angle i false t).symm)
    0 ((M.calibrate i true).trans (M.calibrate i false).symm)

theorem sum (t : I) : M.delta 0 false t + M.delta 1 false t + M.delta 2 false t = -π := by
  refine lifted_sum (M.continuous_delta 0 false) (M.continuous_delta 1 false)
    (M.continuous_delta 2 false) ?_ 0 ?_ t
  · intro s
    have h := angles_mul (M.product s)
    simp only [Angle.coe_add, M.angle] at h ⊢
    exact h
  · unfold delta
    rw [M.calibrate, M.calibrate, M.calibrate]
    ring

theorem winding :
    ∃ N : Fin 3 → ℤ, N 0 + N 1 + N 2 = -1 ∧
      ∀ i b, M.delta i b 1 = (M.ratio i 1).arg + 2 * π * N i :=
  ideal_integers (fun i => M.ratio i 1) (fun i b => M.delta i b 1)
    (M.product 1) M.adjacent M.upper (M.sum 1) (fun i => congr_fun (M.swap i) 1)
    (fun i => M.angle i false 1)
end IdealMovie

theorem principal_lift {x : ℝ} (h : 0 ≤ sin x) :
    (arccos (cos x) : Angle) = (x : Angle) := by
  have h0 : 0 ≤ (x : Angle).toReal := by
    by_contra! hneg
    have he := sin_neg_of_neg_of_neg_pi_lt hneg (Angle.toReal_mem_Ioc _).1
    rw [Angle.sin_toReal, Angle.sin_coe] at he
    exact he.not_ge h
  have he := arccos_cos h0 (Angle.toReal_mem_Ioc _).2
  rw [Angle.cos_toReal, Angle.cos_coe] at he
  rw [he, Angle.coe_toReal]

/-- At a collapsing axis the Möbius ratio has the constant path 1 at time 0.
The other axis need not collapse. -/
structure Shrink where
  ray : I × I → ℂ
  cont : Continuous ray
  nonzero : ∀ p, ray p ≠ 0
  startOffset : I → ℝ
  endOffset : I → ℝ
  startCont : Continuous startOffset
  endCont : Continuous endOffset
  startZero : startOffset 1 = 0
  endZero : endOffset 1 = 0
  orientation : ∀ t, 0 ≤ sin (variation (fun s => ray (t,s)) + startOffset t - endOffset t)

namespace Shrink
variable (S : Shrink)
def lift (t : I) := variation (fun s => S.ray (t,s)) + S.startOffset t - S.endOffset t
def phi (t : I) := arccos (cos (S.lift t))
def collapses : Prop :=
  (∀ s, S.ray (0,s) = 1) ∧ S.startOffset 0 = 0 ∧ S.endOffset 0 = 0

theorem lift_cont : Continuous S.lift :=
  ((continuous_variation S.cont S.nonzero).add S.startCont).sub S.endCont

theorem phi_range (t : I) : S.phi t ∈ Set.Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩

theorem propagate {w : ℝ} {N : ℤ} (hw : w ∈ Set.Icc 0 π)
    (he : variation (fun s => S.ray (1,s)) = w + 2 * π * N) :
    ∀ t, S.lift t = S.phi t + 2 * π * N := by
  have hp : Continuous S.phi := continuous_arccos.comp (continuous_cos.comp S.lift_cont)
  refine fixed_winding S.lift_cont hp (fun t => (principal_lift (S.orientation t)).symm) 1 ?_
  have h : S.lift 1 = w + 2 * π * N := by
    simp only [lift, S.startZero, S.endZero, add_zero, sub_zero, he]
  have hw' : (S.lift 1 : Angle) = (w : Angle) :=
    Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨N, by rw [h]; ring⟩
  have hh : cos (S.lift 1) = cos w := by rw [← Angle.cos_coe, hw', Angle.cos_coe]
  rw [phi, hh, arccos_cos hw.1 hw.2, h]

theorem collapse_zero {N : ℤ} (hc : S.collapses)
    (h : S.lift 0 = S.phi 0 + 2 * π * N) : N = 0 := by
  have hv : variation (fun s => S.ray (0,s)) = 0 := by
    rw [variation_eq_of_lift (f := fun _ => (1 : ℂ).arg) continuous_const
      (fun t => by rw [hc.1 t]), sub_self]
  have hl : S.lift 0 = 0 := by simp [lift, hv, hc.2.1, hc.2.2]
  rw [phi, hl, cos_zero, arccos_one, zero_add] at h
  have hm := (mul_eq_zero.mp h.symm).resolve_left (show 2 * π ≠ 0 by positivity)
  exact_mod_cast hm

/-- A relative homotopy is enough, with no injectivity conditions on the new path. -/
theorem transfer {γ : I → ℂ} {H : I × I → ℂ} (hH : Continuous H) (hn : ∀ p, H p ≠ 0)
    (h0 : ∀ s, H (0,s) = S.ray (0,s)) (h1 : ∀ s, H (1,s) = γ s)
    (hs : ∀ t, H (t,0) = H (0,0)) (he : ∀ t, H (t,1) = H (0,1)) :
    variation γ + S.startOffset 0 - S.endOffset 0 = S.lift 0 := by
  have hv := variation_homotopy hH hn 0 hs he 1
  simp only [h1, h0] at hv
  rw [lift, hv]
end Shrink

end
end CFMP7.Winding
