import Lean_Code.Foundations.Descent.AmbientMetric

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Hyperbolic Filter Topology Metric
noncomputable section

def identifyH : H ≃ Model := ⟨Model.mk,Model.pt,fun _ => rfl,fun _ => rfl⟩

theorem hyp_continuous (x : H) : Continuous (fun y : H => hypDist y x) := by
  have hc : Continuous (fun y : H => -lorentz y.val x.val) := by
    have hu : Continuous (fun v : V4 => -lorentz v x.val) := by unfold lorentz; fun_prop
    exact hu.comp continuous_subtype_val
  exact (hc.add (((hc.pow 2).sub continuous_const).sqrt)).log fun y =>
    (add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (product_one y x))
      (Real.sqrt_nonneg _)).ne'

theorem identifyH_continuous : Continuous identifyH := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  change Filter.Tendsto (fun y : H => hypDist y x) _ _
  have hx : hypDist x x = 0 := dist_self (identifyH x)
  simpa only [hx] using ((hyp_continuous x).tendsto x)

theorem closed_H : IsClosed {v : V4 | lorentz v v = -1 ∧ 0 < v 0} := by
  have h : {v : V4 | lorentz v v = -1 ∧ 0 < v 0} =
      {v : V4 | lorentz v v = -1} ∩ {v : V4 | 1 ≤ v 0} := by
    ext x
    exact ⟨fun hx => ⟨hx.1,ht_one ⟨x,hx⟩⟩,fun hx => ⟨hx.1,zero_lt_one.trans_le hx.2⟩⟩
  rw [h]
  exact (isClosed_eq (by unfold lorentz;fun_prop) continuous_const).inter
    (isClosed_le continuous_const (continuous_apply _))

theorem compact_height (R : ℝ) : IsCompact {x : H | x.val 0 ≤ R} := by
  have h : Topology.IsClosedEmbedding (fun x : H => x.val) :=
    closed_H.isClosedEmbedding_subtypeVal
  have hh := h.isCompact_preimage (isCompact_Icc
    (a := (fun _ : Fin 4 => -R)) (b := fun _ => R))
  refine hh.of_isClosed_subset (isClosed_le ((continuous_apply _).comp continuous_subtype_val) continuous_const) ?_
  intro x hx
  change x.val 0 ≤ R at hx
  have hb (j : Fin 4) : |x.val j| ≤ R := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (abs_of_pos x.property.2).trans_le hx
    · rw [← klein_times,abs_mul,abs_of_pos x.property.2]
      exact (mul_le_of_le_one_left x.property.2.le (klein_coord x i)).trans hx
  exact ⟨fun i => (abs_le.mp (hb i)).1,fun i => (abs_le.mp (hb i)).2⟩

theorem finite_height (x y : Model) {r : ℝ} (h : x ∈ closedBall y r) :
    x.pt.val 0 ≤ 2*y.pt.val 0*Real.cosh r := by
  change hypDist x.pt y.pt ≤ r at h
  have hp := (hyp_distance x.pt y.pt).1
  have he : Real.cosh (hypDist x.pt y.pt) ≤ Real.cosh r :=
    le_of_not_gt fun h' => h.not_gt ((cosh_lt (hp.trans h) hp).mp h')
  have hy := y.pt.property.2
  exact (height_cosh hyp_distance x.pt y.pt).1.trans
    (mul_le_mul_of_nonneg_left he (by positivity))

instance proper_model : ProperSpace Model where
  isCompact_closedBall y r := by
    have hc := (compact_height (2*y.pt.val 0*Real.cosh r)).image identifyH_continuous
    exact hc.of_isClosed_subset isClosed_closedBall
      (fun x hx => ⟨x.pt,finite_height _ _ hx,rfl⟩)

theorem complete_model : CompleteSpace Model := inferInstance

theorem model_inverse : Continuous Model.pt := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let R := 2*x.pt.val 0*Real.cosh 1
  let S := {v : H | v.val 0 ≤ R}
  have local_eq (s : Set H) :
      {y : Model | y.pt ∈ s} ∩ closedBall x 1 =
        (identifyH '' (S ∩ s)) ∩ closedBall x 1 := by
    ext y
    constructor
    · exact fun h => ⟨⟨y.pt,⟨finite_height y x h.2,h.1⟩,rfl⟩,h.2⟩
    · rintro ⟨⟨v,hv,rfl⟩,hy⟩
      exact ⟨hv.2,hy⟩
  have h : ContinuousOn Model.pt (closedBall x 1) := by
    apply continuousOn_iff_isClosed.mpr
    intro s hs
    refine ⟨identifyH '' (S ∩ s), ((compact_height R).inter_right hs).image
      identifyH_continuous |>.isClosed,?_⟩
    exact local_eq s
  exact h.continuousAt (closedBall_mem_nhds _ zero_lt_one)

def identifyHomeo : H ≃ₜ Model := ⟨identifyH,identifyH_continuous,model_inverse⟩

end
end CFMP7.Descent.Rigidity
