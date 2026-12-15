import Lean_Code.Proofs.Global.ConeAngle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! R2 Lemma 7.2. A directed sector subtending less than pi is a ball
for the angular distance. Endpoints are a finite null set. -/
noncomputable section
namespace CFMPA.Dir.Sector
open CFMPA.HalfPlane Real Set MeasureTheory

abbrev S := AddCircle (2*π)
local instance period : Fact (0 < 2*π) := ⟨by positivity⟩

theorem norm_angle (a : Angle) : ‖a‖ = |a.toReal| := by
  conv_lhs => rw [← Angle.coe_toReal a]
  change ‖(a.toReal : S)‖ = _
  apply (AddCircle.norm_coe_eq_abs_iff (2*π) (by positivity : 2*π ≠ 0)).mpr
  rw [abs_of_pos (by positivity : 0 < 2*π),mul_div_cancel_left₀ _ (by norm_num)]
  exact a.abs_toReal_le_pi

def center (u : XY) (α : ℝ) : S := (direction u + ((α/2 : ℝ) : Angle) : Angle)

variable {u v : XY} {α : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : α ∈ Ioo (0:ℝ) π) (h : (α : Angle) = direction v - direction u)

include h in
theorem formulas (x : XY) :
    let a : Angle := direction x - (direction u + ((α/2 : ℝ) : Angle))
    Angle.sin (direction x - direction u) = sin (α/2 + a.toReal) ∧
    Angle.sin (direction v - direction x) = sin (α/2 - a.toReal) := by
  intro a
  rw [← Angle.sin_coe,← Angle.sin_coe (α/2-a.toReal),Angle.coe_add,Angle.coe_sub,
    Angle.coe_toReal]
  have half : ((α/2 : ℝ) : Angle) + ((α/2 : ℝ) : Angle) = (α : Angle) := by
    rw [← Angle.coe_add,add_halves]
  constructor
  · congr 1; unfold a; abel
  · have H : direction v = ((α/2 : ℝ) : Angle) + ((α/2 : ℝ) : Angle) + direction u := by
      rw [half,h]; abel
    rw [H]
    congr 1; unfold a; abel

include hu hv ha h
theorem closed {x : XY} (hx : x ≠ 0)
    (hl : 0 ≤ det u x) (hr : 0 ≤ det x v) :
    (direction x : S) ∈ Metric.closedBall (center u α) (α/2) := by
  let a : Angle := direction x - (direction u + ((α/2 : ℝ) : Angle))
  have e := formulas h x
  rw [det_angle hu hx,e.1] at hl
  rw [det_angle hx hv,e.2] at hr
  have H (y) (hy : y ≠ 0) := norm_pos_iff.mpr (asComplex_ne hy)
  have L : 0 ≤ sin (α/2 + a.toReal) := nonneg_of_mul_nonneg_right hl (mul_pos (H _ hu) (H _ hx))
  have R : 0 ≤ sin (α/2 - a.toReal) := nonneg_of_mul_nonneg_right hr (mul_pos (H _ hx) (H _ hv))
  rw [Metric.mem_closedBall,dist_eq_norm]
  change ‖a‖ ≤ α/2
  rw [norm_angle,abs_le]
  constructor
  · by_contra! hh
    exact L.not_gt (sin_neg_of_neg_of_neg_pi_lt (by linarith)
      (by linarith [ha.1,a.toReal_mem_Ioc.1]))
  · by_contra! hh
    exact R.not_gt (sin_neg_of_neg_of_neg_pi_lt (by linarith)
      (by linarith [ha.1,a.toReal_mem_Ioc.2]))

theorem opened {x : XY} (hx : x ≠ 0)
    (hs : (direction x : S) ∈ Metric.ball (center u α) (α/2)) :
    0 < det u x ∧ 0 < det x v := by
  let a : Angle := direction x - (direction u + ((α/2 : ℝ) : Angle))
  rw [Metric.mem_ball,dist_eq_norm] at hs
  change ‖a‖ < α/2 at hs
  rw [norm_angle,abs_lt] at hs
  have e := formulas h x
  rw [det_angle hu hx,det_angle hx hv,e.1,e.2]
  have H (y) (hy : y ≠ 0) := norm_pos_iff.mpr (asComplex_ne hy)
  exact ⟨mul_pos (mul_pos (H _ hu) (H _ hx))
    (sin_pos_of_pos_of_lt_pi (by change 0 < α/2 + a.toReal;linarith)
      (by change α/2 + a.toReal < π;linarith [ha.2])),
    mul_pos (mul_pos (H _ hx) (H _ hv))
    (sin_pos_of_pos_of_lt_pi (by change 0 < α/2 - a.toReal;linarith)
      (by change α/2 - a.toReal < π;linarith [ha.2]))⟩

omit hu hv ha h in
theorem ball_volume (c : S) (r : ℝ) (hr : 2*r ≤ 2*π) :
    volume (Metric.ball c r) = ENNReal.ofReal (2*r) := by
  let E : Set S := {c + (r : S), c - (r : S)}
  letI : NoAtoms (volume : Measure S) := ⟨fun x => by
    rw [← Metric.closedBall_zero,AddCircle.volume_closedBall,mul_zero,min_eq_right (by positivity),ENNReal.ofReal_zero]⟩
  have hz : volume E = 0 := (show E.Finite by simp [E]).measure_zero _
  have sub : Metric.closedBall c r \ E ⊆ Metric.ball c r := by
    rintro θ ⟨h,hn⟩
    rw [Metric.mem_closedBall,dist_eq_norm] at h
    rw [Metric.mem_ball,dist_eq_norm]
    apply h.lt_of_ne
    intro he
    let a : Angle := θ - c
    have H : |a.toReal| = r := (norm_angle a).symm.trans he
    apply hn
    rcases abs_cases a.toReal with ⟨hh,_⟩|⟨hh,_⟩
    · have eq : a.toReal = r := hh.symm.trans H
      have ha : θ - c = (r : S) := (Angle.coe_toReal a).symm.trans (congrArg Angle.coe eq)
      exact Or.inl (by rw [add_comm]; exact sub_eq_iff_eq_add.mp ha)
    · have eq : a.toReal = -r := by linarith
      have ha : θ - c = -(r : S) :=
        (Angle.coe_toReal a).symm.trans ((congrArg Angle.coe eq).trans (Angle.coe_neg _))
      exact Or.inr (by rw [sub_eq_add_neg,add_comm]; exact sub_eq_iff_eq_add.mp ha)
  have hu := measure_mono (μ := volume) sub
  rw [measure_diff_null hz] at hu
  rw [le_antisymm (measure_mono Metric.ball_subset_closedBall) hu,
    AddCircle.volume_closedBall,min_eq_right hr]

end CFMPA.Dir.Sector
