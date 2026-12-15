import Lean_Code.Proofs.Volume.Pivot

/-! Independence of the codimension two coarea integral from the order
of the supporting walls and the two eliminated coordinates. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory

def edgeTerm (A : Realization.Gram) (k : Wall → Fin 3) (w v : Wall) :=
  edgeIntegral A (normal A w) (k w) (normal A v)
    (edgePivot (normal A w) (k w) (normal A v))
    (fun y => 1/q A (graph (normal A w) (k w) y)) / |grad (normal A w) (k w)|

theorem edgeIntegral_chart (A : Realization.Gram) {b d : Vec} {i j : Fin 3} {k : Fin 2}
    (hi : grad b i ≠ 0) (hk : planeGrad b i d k ≠ 0) {g : ℝ → Param}
    (hg : edgeChart b d j g) (f : Param → ℝ) :
    edgeIntegral A b i d k (fun y => f (graph b i y)) / |grad b i| =
      (∫ t, (region A).indicator f (g t)) / |cross b d j| := by
  rw [← chart_integral_eq (curve_chart hi hk) hg ((region A).indicator f),cross_abs hi]
  have hm : MeasurableSet (edgeGraph b i d k ⁻¹' face A b i) := by
    refine (compact_graph A b i).measurableSet.preimage ?_
    have hc : Continuous (edgeGraph b i d k) := by
      apply continuous_pi
      intro a
      refine k.succAboveCases ?_ (fun u => ?_) a
      · simp only [edgeGraph,axis_k,edgeHeight]; fun_prop
      · simp only [edgeGraph,axis_other]; fun_prop
    exact hc.measurable
  rw [edgeIntegral,← integral_indicator hm,div_div, mul_comm]
  rfl

theorem edgeTerm_chart {A : Realization.Gram} {k : Wall → Fin 3} {w v : Wall} {j : Fin 3}
    (hi : grad (normal A w) (k w) ≠ 0) (hv : v ∈ neighbors w) {g : ℝ → Param}
    (hg : edgeChart (normal A w) (normal A v) j g) :
    edgeTerm A k w v = (∫ t, (region A).indicator (fun p => 1/q A p) (g t)) /
      |cross (normal A w) (normal A v) j| :=
  edgeIntegral_chart A hi (edgePivot_ne hi hv) hg (fun p => 1/q A p)

theorem neighbor_symm {w v : Wall} (h : v ∈ neighbors w) : w ∈ neighbors v := by
  rw [neighbor_iff] at *
  cases w <;> cases v <;> simp only [adjacent] at h ⊢ <;> exact Ne.symm h

theorem edgeTerm_symm {A : Realization.Gram} {k : Wall → Fin 3}
    (hk : ∀ w, grad (normal A w) (k w) ≠ 0) {w v : Wall} (h : v ∈ neighbors w) :
    edgeTerm A k w v = edgeTerm A k v w := by
  have hc := curve_chart (hk w) (edgePivot_ne (hk w) h)
  rw [edgeTerm_chart (hk w) h hc,edgeTerm_chart (hk v) (neighbor_symm h) (chart_rev hc),
    cross_rev (normal A w),abs_neg]

end CFMPA.Density.Flux
