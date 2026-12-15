import Lean_Code.Foundations.Shared.Spec
import Mathlib.MeasureTheory.Measure.Hausdorff

namespace CFMP7.Spec
open Filter MeasureTheory MeasureTheory.Measure Metric EMetric
open scoped ENNReal Topology

theorem FiniteVolume.hausdorff {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : FiniteVolume X) : hausdorffMeasure 3 (Set.univ : Set X) < ⊤ := by
  obtain ⟨C,h⟩ := h
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n) : 0 < δ n := by unfold δ; positivity
  choose N x r hr hc hs using fun n => h (δ n) (hp n)
  let t (n : ℕ) (i : Fin (N n)) := ball (x n i) (r n i)
  have bd (n i) : ediam (t n i) ≤ ENNReal.ofReal (2*r n i) := by
    refine ediam_le_of_forall_dist_le fun u hu v hv => ?_
    exact (dist_triangle_right u v (x n i)).trans
      (by rw [two_mul]; exact add_le_add (mem_ball.mp hu).le (mem_ball.mp hv).le)
  have lim : Tendsto (fun n => ENNReal.ofReal (2*δ n)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp (hδ.const_mul 2)
  have H := hausdorffMeasure_le_liminf_sum 3 Set.univ _ lim t
    (.of_forall fun n i => (bd _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact (hr n i).2.le)))
    (.of_forall fun n y _ => Set.mem_iUnion.mpr (hc n y))
  refine lt_of_le_of_lt (H.trans ?_) (ENNReal.ofReal_lt_top (r := C))
  conv_rhs => rw [← liminf_const (f := (atTop : Filter ℕ)) (b := ENNReal.ofReal C)]
  refine liminf_le_liminf ?_
  refine .of_forall fun n => le_trans ?_ (ENNReal.ofReal_le_ofReal (hs n))
  have pos (i) : 0 ≤ 2*r n i := mul_nonneg (by norm_num) (hr n i).1.le
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (pos i) 3)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_pow (pos i),show (3:ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  exact pow_le_pow_left' (bd n i) _


def FiniteHausdorff (X : Type) [MetricSpace X] : Prop :=
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  hausdorffMeasure 3 (Set.univ : Set X) < ⊤

theorem FiniteVolume.finite_hausdorff {X : Type} [MetricSpace X] (h : FiniteVolume X) :
    FiniteHausdorff X := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  exact h.hausdorff

theorem Atlas.finite_hausdorff {T : Type} {P : Realization.Pairing T}
    {G : T → Realization.Gram} {c : Realization.Compatible P G} (a : Atlas c) :
    ∃ m : MetricSpace (Realization.Glued c),
      metricTopology m = (inferInstance : TopologicalSpace (Realization.Glued c)) ∧
      LocalPieces c m ∧ @FiniteHausdorff (Realization.Glued c) m := by
  obtain ⟨m,ht,hp,_,hv,_⟩ := a
  exact ⟨m,ht,hp,hv.finite_hausdorff⟩

end CFMP7.Spec
