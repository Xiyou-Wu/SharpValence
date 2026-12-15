import Lean_Code.Proofs.Descent.Fubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Quadratic moment of a three-dimensional cross-polytope. -/
noncomputable section
namespace CFMPA.Oct
open CFMPA.Density Set MeasureTheory Real

private def clip (r : ℝ) (f : ℝ → ℝ) (t : ℝ) := if |t| ≤ r then f |t| else 0

private theorem clip_integral (r : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t, clip r f t) = if 0 ≤ r then 2 * ∫ t in (0 : ℝ)..r, f t else 0 := by
  by_cases h : 0 ≤ r
  · rw [if_pos h]
    have eq : clip r f = (Icc (-r) r).indicator (fun t => f |t|) := by
      ext t
      simp only [clip,Set.indicator,mem_Icc,abs_le]
    have hc : Continuous (fun t : ℝ => f |t|) := by fun_prop
    rw [eq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -r ≤ r by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-r) 0) (hc.intervalIntegrable 0 r)]
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := r) (fun t : ℝ => f |t|)
    simp only [abs_neg,neg_zero] at he
    rw [← he,← two_mul]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun t ht => by simp only [abs_of_nonneg ht.1]
  · have eq : clip r f = fun _ => 0 := by
      ext t
      exact if_neg (not_le_of_gt ((lt_of_not_ge h).trans_le (abs_nonneg t)))
    rw [eq,if_neg h,integral_zero]

private def poly3 (x y z : ℝ) := 1 + 2 * (x^2 + y^2 + z^2)
private def poly2 (r x y : ℝ) :=
  2 * ((1+2*(x^2+y^2))*(r-x-y) + 2/3*(r-x-y)^3)
private def poly1 (r x : ℝ) := 2 * (1+2*x^2)*(r-x)^2 + 4/3*(r-x)^4

private theorem int3 (r x y : ℝ) :
    (∫ z, clip (r-x-|y|) (poly3 x |y|) z) = clip (r-x) (poly2 r x) y := by
  let F := fun t : ℝ => (1+2*(x^2+|y|^2))*t + 2/3*t^3
  have hc : Continuous (poly3 x |y|) := by unfold poly3; fun_prop
  have he (t : ℝ) : HasDerivAt F (poly3 x |y| t) t := by
    have d := hasDerivAt_id' t
    convert (d.const_mul (1+2*(x^2+|y|^2))).add ((d.pow 3).const_mul (2/3)) using 1
    unfold poly3
    ring
  rw [clip_integral _ _ hc,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => he t) (hc.intervalIntegrable _ _)]
  unfold clip poly2 F
  simp only [sub_nonneg]
  split_ifs <;> try ring

private theorem int2 (r x : ℝ) :
    (∫ y, clip (r-x) (poly2 r x) y) = if x ≤ r then poly1 r x else 0 := by
  let b := r - x
  let F := fun t : ℝ => 2 * ((1+2*x^2)*(b*t-t^2/2)+2*(b*t^3/3-t^4/4)-(b-t)^4/6)
  have hc : Continuous (poly2 r x) := by unfold poly2; fun_prop
  have he (t : ℝ) : HasDerivAt F (poly2 r x t) t := by
    have d := hasDerivAt_id' t
    have d1 := ((d.const_mul b).sub ((d.pow 2).div_const 2)).const_mul (1+2*x^2)
    have d2 := ((((d.pow 3).const_mul b).div_const 3).sub ((d.pow 4).div_const 4)).const_mul 2
    have d3 := ((d.const_sub b).pow 4).div_const 6
    convert (((d1.add d2).sub d3).const_mul 2) using 1
    unfold poly2 b
    ring
  rw [clip_integral _ _ hc,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => he t) (hc.intervalIntegrable _ _)]
  simp only [sub_nonneg]
  unfold poly1 F b
  split <;> ring

private theorem int1 (r : ℝ) (hr : 0 ≤ r) :
    (∫ x, clip r (poly1 r) x) = 4/3*r^3 + 4/5*r^5 := by
  let F := fun t : ℝ => 2 * ((-(r-t)^3)/3 + 2*(r^2*t^3/3-r*t^4/2+t^5/5)) - 4/15*(r-t)^5
  have hc : Continuous (poly1 r) := by unfold poly1; fun_prop
  have he (t : ℝ) : HasDerivAt F (poly1 r t) t := by
    have d := hasDerivAt_id' t
    have d1 := ((d.const_sub r).pow 3).neg.div_const 3
    have d2 := (((((d.pow 3).const_mul (r^2)).div_const 3).sub
      (((d.pow 4).const_mul r).div_const 2)).add ((d.pow 5).div_const 5)).const_mul 2
    have d3 := ((d.const_sub r).pow 5).const_mul (4/15)
    convert (((d1.add d2).const_mul 2).sub d3) using 1
    unfold poly1
    ring
  rw [clip_integral _ _ hc,if_pos hr,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => he t) (hc.intervalIntegrable _ _)]
  unfold F
  ring

def cross (r : ℝ) : Set Param := {y | |y 0| + |y 1| + |y 2| ≤ r}
def quadratic (y : Param) := 1 + 2 * (y 0^2 + y 1^2 + y 2^2)

theorem cross_compact (r : ℝ) : IsCompact (cross r) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun _ : Fin 3 => -r) (b := fun _ => r))
    (isClosed_le (by fun_prop) continuous_const)
  intro x hx
  change |x 0| + |x 1| + |x 2| ≤ r at hx
  have he (i : Fin 3) : |x i| ≤ r := by
    fin_cases i
    · change |x 0| ≤ r
      linarith [abs_nonneg (x 1),abs_nonneg (x 2)]
    · change |x 1| ≤ r
      linarith [abs_nonneg (x 0),abs_nonneg (x 2)]
    · change |x 2| ≤ r
      linarith [abs_nonneg (x 0),abs_nonneg (x 1)]
  exact ⟨fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩

private theorem lines (f : Param → ℝ) (hf : Integrable f) :
    (∫ p, f p) = ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, f (Flux.line 2 ![x,y] z) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 2).symm
  let g := fun t : Flux.Slice => ∫ z : ℝ, f (Flux.line 2 t z)
  have hg : Integrable g := (he.integrable_comp_of_integrable hf).integral_prod_right
  have hm := (volume_preserving_finTwoArrow ℝ).symm
  rw [Flux.by_lines 2 hf]
  exact ((hm.integral_comp' g).symm.trans
    (integral_prod _ (hm.integrable_comp_of_integrable hg)))

private theorem clip_id (r x y z : ℝ) :
    (cross r).indicator quadratic (Flux.line 2 ![x,y] z) =
      clip (r-|x|-|y|) (poly3 |x| |y|) z := by
  have ez : Flux.line 2 ![x,y] z 2 = z := Flux.line_i _ _ _
  have ex : Flux.line 2 ![x,y] z 0 = x := Flux.line_other _ _ _ 0
  have ey : Flux.line 2 ![x,y] z 1 = y := Flux.line_other _ _ _ 1
  simp only [Set.indicator,cross,Set.mem_setOf,ez,ex,ey,quadratic,clip,poly3,sq_abs]
  split_ifs <;> first | rfl | linarith

theorem quadratic_moment (r : ℝ) (hr : 0 ≤ r) :
    (∫ y in cross r, quadratic y) = 4/3*r^3 + 4/5*r^5 := by
  have hc : Continuous quadratic := by unfold quadratic; fun_prop
  have hi : Integrable ((cross r).indicator quadratic) := (hc.continuousOn.integrableOn_compact (cross_compact r)).integrable_indicator
    (cross_compact r).measurableSet
  rw [← integral_indicator (cross_compact r).measurableSet,lines _ hi]
  simp only [clip_id,int3,int2]
  exact int1 r hr

end CFMPA.Oct
