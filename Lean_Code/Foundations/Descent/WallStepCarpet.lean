import Lean_Code.Foundations.Descent.WallStepDisks
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Spec Real Set Metric Annulus MeasureTheory LogDisk

def Residue {J : Type} (height : ℝ) (center : J → ℂ) (rad : J → ℝ) :=
  {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp height ∧ ∀ i, rad i ≤ dist z (center i)}

private theorem small_cover {points : Set ℂ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ (num : ℕ) (centers : Fin num → ℂ) (radii : Fin num → ℝ),
    (∀ i, 0 < radii i) ∧ points ⊆ ⋃ i, ball (centers i) (radii i) ∧
    (∑ i, radii i ^ 2) < ε) : volume points = 0 := by
  apply le_antisymm _ (zero_le _)
  apply ENNReal.le_of_forall_pos_le_add
  intro eps heps _
  have pos : (0:ℝ) < eps := by exact_mod_cast heps
  let area := volume (ball (0:ℂ) 1)
  let cap := area.toReal + 1
  have big : 0 < cap := by unfold cap; positivity
  have le : area ≤ ENNReal.ofReal cap := by
    have fin : area ≠ ⊤ := measure_ball_lt_top.ne
    exact (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal (by unfold cap; linarith))
  obtain ⟨num,centers,radii,pr,sub,bound⟩ := h (eps / cap) (div_pos pos big)
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le volume _).trans ?_)
  have eq (i) : volume (ball (centers i) (radii i)) = ENNReal.ofReal (radii i ^ 2) * area := by
    rw [Measure.addHaar_ball_of_pos volume _ (pr i),Complex.finrank_real_complex]
  simp_rw [eq]
  rw [← Finset.sum_mul,zero_add,← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (radii i))]
  refine (mul_le_mul_of_nonneg_left le (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => sq_nonneg (radii i))]
  exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀ big).mp bound).le

private theorem chord_bound {x y z : Space} {r : ℝ} (hx : chordSq x z < r^2)
    (hy : chordSq y z < r^2) : chordSq x y < 4*r^2 := by
  have le (i) : (x i - y i)^2 ≤ 2 * (x i - z i)^2 + 2 * (y i - z i)^2 := by
    nlinarith [sq_nonneg (x i + y i - 2*z i)]
  simp only [chordSq,Fin.sum_univ_three] at *
  linarith [le 0,le 1,le 2]

theorem Axis.null_preimage {u v : V4} (axis : Axis u v) {K : Set H} (null : NullAtInfinity K)
    {points : Set ℂ} (bound : ∀ z ∈ points, ‖z‖ ≤ exp axis.height)
    (incl : MapsTo axis.sky points (ideal K)) : volume points = 0 := by
  classical
  have cont : Continuous axis.mass := (continuous_apply 0).comp axis.lift_cont
  obtain ⟨atMax,_,maximal⟩ := (isCompact_closedBall (0:ℂ) (exp axis.height)).exists_isMaxOn
    ⟨0,mem_closedBall_self (exp_pos _).le⟩ cont.continuousOn
  let cap := axis.mass atMax
  have pos : 0 < cap := axis.mass_pos _
  have le (z) (hz : z ∈ points) : axis.mass z ≤ cap :=
    maximal (show z ∈ closedBall (0:ℂ) (exp axis.height) by
      rw [mem_closedBall,dist_zero_right]; exact bound _ hz)
  apply small_cover
  intro eps heps
  obtain ⟨num,dirs,radii,good,cover,total⟩ := null (eps / cap^2) (by positivity)
  have select (i : Fin num) : ∃ w : ℂ, ∀ z ∈ points, chordSq (axis.sky z) (dirs i) < radii i ^ 2 →
      dist z w < cap * radii i := by
    by_cases hit : ∃ w ∈ points, chordSq (axis.sky w) (dirs i) < radii i ^ 2
    · obtain ⟨w,hw,hclose⟩ := hit
      refine ⟨w,fun z hz near => ?_⟩
      have low := mul_lt_mul_of_pos_left (chord_bound near hclose)
        (mul_pos (axis.mass_pos z) (axis.mass_pos w))
      rw [axis.scaled_chord] at low
      have high := mul_le_mul_of_nonneg_right
        (mul_le_mul (le z hz) (le w hw) (axis.mass_pos w).le pos.le) (show 0 ≤ 4*radii i^2 by positivity)
      nlinarith only [low.trans_le high,mul_pos pos (good i).1,dist_nonneg (x := z) (y := w)]
    · exact ⟨0,fun z hz near => (hit ⟨z,hz,near⟩).elim⟩
  choose centers hcenters using select
  refine ⟨num,centers,fun i => cap * radii i,fun i => mul_pos pos (good i).1,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := cover _ (incl hz)
    exact mem_iUnion.mpr ⟨i,mem_ball.mpr (hcenters i z hz hi)⟩
  · simp_rw [mul_pow]
    rw [← Finset.mul_sum,mul_comm]
    exact (lt_div_iff₀ (sq_pos_of_pos pos)).mp total

namespace Chart
variable {I : Type} {K : Set H} {n : I → V4} {p : Fin 2 → I} (chart : Chart K n p)

theorem trace_iff (z : ℂ) : chart.sky z ∈ ideal K ↔ z ∈ Residue chart.height chart.center chart.rad := by
  rw [chart.walls.test (chart.sky_data z).1]
  have inner := chart.inner_eq z
  have outer := chart.outer_eq z
  have mass := chart.mass_pos z
  have both := mul_pos (exp_pos chart.height) mass
  have disk (i : Other p) : chart.rad i ≤ dist z (chart.center i) ↔
      lorentz (light (chart.sky z)) (n i.val) ≤ 0 := by
    have pos := chart.range_rad i |>.1
    have h := chart.disk_eq z i
    rw [neg_mul,neg_mul] at h
    conv_rhs => rw [← mul_le_mul_iff_right₀ (mul_pos pos mass),mul_zero]
    constructor <;> intro hle <;> nlinarith [dist_nonneg (x := z) (y := chart.center i)]
  constructor
  · intro side
    refine ⟨?_,?_,fun i => (disk i).mpr (side _)⟩
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos mass.le (side (p 0)),norm_nonneg z]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos both.le (side (p 1)),exp_pos chart.height,norm_nonneg z]
  · rintro ⟨lo,hi,holes⟩ i
    by_cases left : i = p 0
    · subst i
      exact nonpos_of_mul_nonpos_right (by rw [inner]; nlinarith) mass
    by_cases right : i = p 1
    · subst i
      exact nonpos_of_mul_nonpos_right (by rw [outer]; nlinarith) both
    exact (disk ⟨i,left,right⟩).mp (holes _)

theorem null_residue (null : NullAtInfinity K) : volume (Residue chart.height chart.center chart.rad) = 0 :=
  chart.null_preimage null (fun _ hz => hz.2.1) (fun z hz => (chart.trace_iff z).mpr hz)

theorem carpet (null : NullAtInfinity K) : Carpet chart.height chart.center chart.rad := by
  refine ⟨chart.pos,fun i => (chart.range_rad i).1,fun i => by linarith [(chart.bounds i).1],
    fun i => ball_subset_band (chart.bounds i),chart.apart,?_⟩
  apply measure_mono_null _ (chart.null_residue null)
  rintro z ⟨⟨lo,hi⟩,avoid⟩
  exact ⟨lo.le,hi.le,fun i => le_of_not_gt fun ht => avoid (mem_iUnion.mpr ⟨i,mem_ball.mpr ht⟩)⟩

theorem inner (z : ℂ) : ‖z‖ = 1 ↔ lorentz (light (chart.sky z)) (n (p 0)) = 0 := by
  rw [← mul_eq_zero_iff_left (chart.mass_pos z).ne',chart.inner_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem outer (z : ℂ) : ‖z‖ = exp chart.height ↔ lorentz (light (chart.sky z)) (n (p 1)) = 0 := by
  rw [← mul_eq_zero_iff_left (mul_pos (exp_pos chart.height) (chart.mass_pos z)).ne',chart.outer_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z,exp_pos chart.height]

theorem rim (z : ℂ) (i : Other p) : dist z (chart.center i) = chart.rad i ↔
    lorentz (light (chart.sky z)) (n i.val) = 0 := by
  have pos := (chart.range_rad i).1
  rw [← mul_eq_zero_iff_left (mul_ne_zero (neg_ne_zero.mpr pos.ne') (chart.mass_pos z).ne'),
    ← chart.disk_eq]
  constructor <;> intro h <;> nlinarith [dist_nonneg (x := z) (y := chart.center i)]

theorem circle (z : ℂ) (i : I) (he : lorentz (light (chart.sky z)) (n i) = 0) :
    z ∈ Residue chart.height chart.center chart.rad :=
  (chart.trace_iff z).mp (circle_ideal (chart.walls.unit i) (chart.walls.inc i) (chart.sky_data z).1 he)

end Chart
end CFMP7.Descent.Rigidity.WallStep
