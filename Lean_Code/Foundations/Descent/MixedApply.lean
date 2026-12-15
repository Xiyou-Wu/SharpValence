import Lean_Code.Foundations.Descent.MixedCoords
import Lean_Code.Foundations.Descent.MixedCover

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Real Set LogDisk LogDisk.Coords Metric Filter MeasureTheory Topology

variable {I : Type} {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ}

theorem residue_compact (L : ℝ) (c : I → ℂ) (r : I → ℝ) : IsCompact (Residue L c r) := by
  apply (isCompact_closedBall (0:ℂ) (exp L)).of_isClosed_subset
  · have eq : Residue L c r = {z : ℂ | 1 ≤ ‖z‖} ∩
        ({z : ℂ | ‖z‖ ≤ exp L} ∩ ⋂ i, {z | r i ≤ dist z (c i)}) := by
      ext z; simp only [Residue,mem_setOf_eq,mem_inter_iff,mem_iInter]
    rw [eq]
    exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.dist continuous_const)))
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact hz.2.1

namespace Marked
variable (tr : Marked L M c r b s)

theorem radial_bound (z w : Residue L c r) :
    |radial tr.map z.val - radial tr.map w.val| ≤ dist z.val w.val + dist (tr.move z).val (tr.move w).val := by
  rw [radial,radial,tr.map_eq z.property,tr.map_eq w.property]
  have src := abs_le.mp (log_bound z.property.1 w.property.1)
  have dst := abs_le.mp (log_bound (tr.move z).property.1 (tr.move w).property.1)
  exact abs_le.mpr (by constructor <;> linarith)

theorem horizontal_null : volume (mixedH (Residue L c r) (radial tr.map)) = 0 := by
  have part (angle : Residue L c r → ℝ) (lip : ∀ z w, |angle z - angle w| ≤ π * dist z.val w.val) :
      volume (Set.range fun z => (angle z,radial tr.map z.val)) = 0 := by
    apply tr.control.mixed_range_null (residue_compact _ _ _) (residue_compact _ _ _)
      tr.source_null tr.target_null angle (fun z => radial tr.map z.val)
    intro z
    refine ⟨π,Eventually.of_forall fun w => ⟨lip z w,(tr.radial_bound z w).trans ?_⟩⟩
    exact le_mul_of_one_le_left (add_nonneg dist_nonneg dist_nonneg) (by linarith [pi_gt_three])
  apply measure_mono_null (horizontal_cover _ _)
  apply measure_union_null
  · exact part _ fun z w => fold_bound z.property.1 w.property.1
  · apply part
    intro z w
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact fold_bound z.property.1 w.property.1

theorem unit_compare {z w : ℂ} {a d : ℝ} {rev : Bool} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖)
    (first : site (log ‖z‖) a = orient rev z) (second : site (log ‖w‖) d = orient rev w) :
    dist (site 0 a) (site 0 d) ≤ dist z w := by
  have less := Coords.compare (log ‖z‖) (log ‖w‖) a d
    (by rw [exp_log (zero_lt_one.trans_le hz)]; exact hz)
    (by rw [exp_log (zero_lt_one.trans_le hw)]; exact hw)
  rwa [first,second,dist_orient] at less

theorem shift_bound (a d u v : ℝ) (small : |u-v| ≤ π) :
    |u-v| ≤ π * (dist (site 0 a) (site 0 d) + dist (site 0 (a+u)) (site 0 (d+v))) := by
  refine (phase_bound small).trans (mul_le_mul_of_nonneg_left ?_ pi_pos.le)
  have eq (a d u : ℝ) : dist (site 0 a) (site 0 d) = dist (site 0 (a+u)) (site 0 (d+u)) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [Coords.chord,Coords.chord,add_sub_add_right_eq_sub]
  rw [eq u v a,add_comm u a,add_comm v a,eq a d v,add_comm (dist _ _)]
  exact (dist_triangle _ (site 0 (d+v)) _).trans_eq (by rw [dist_comm (site 0 (d+v))])

variable {rev : Bool} {v : ℂ → ℝ}

theorem vertical_null (hv : ContinuousOn v (Residue L c r))
    (lift : ∀ x y, site x y ∈ Residue L c r →
      site (log ‖tr.map (site x y)‖) (y + v (site x y)) = orient rev (tr.map (site x y))) :
    volume (mixedV (Residue L c r) v) = 0 := by
  have eq (z : Residue L c r) : site (log ‖(tr.move z).val‖) (z.val.arg + v z.val) =
      orient rev (tr.move z).val := by
    have recov := reconstruct z.property.1
    have result := lift (log ‖z.val‖) z.val.arg (recov.symm ▸ z.property)
    rwa [recov,tr.map_eq z.property] at result
  have cont : Continuous (fun z : Residue L c r => v z.val) := continuousOn_iff_continuous_restrict.mp hv
  apply measure_mono_null (show mixedV (Residue L c r) v ⊆
    Set.range (fun z : Residue L c r => (-log ‖z.val‖,v z.val)) from
      fun _ ⟨z,hz,he⟩ => ⟨⟨z,hz⟩,he⟩)
  apply tr.control.mixed_range_null (residue_compact _ _ _) (residue_compact _ _ _)
    tr.source_null tr.target_null (fun z => -log ‖z.val‖) (fun z => v z.val)
  intro z
  refine ⟨π,?_⟩
  have near : ∀ᶠ w : Residue L c r in 𝓝 z, |v z.val - v w.val| < π := by
    have tends := (continuous_const.sub cont).tendsto z (f := fun w => v z.val - v w.val)
    exact tends.abs.eventually (eventually_lt_nhds (by simpa using pi_pos))
  filter_upwards [near] with w small
  constructor
  · rw [neg_sub_neg,abs_sub_comm]
    exact (log_bound z.property.1 w.property.1).trans
      (le_mul_of_one_le_left dist_nonneg (by linarith [pi_gt_three]))
  refine (shift_bound z.val.arg w.val.arg _ _ small.le).trans (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) pi_pos.le)
  · exact unit_compare (rev := false) z.property.1 w.property.1 (reconstruct z.property.1)
      (reconstruct w.property.1)
  · exact unit_compare (tr.move z).property.1 (tr.move w).property.1 (eq z) (eq w)

end Marked
end CFMP7.Descent.Rigidity.WallStep
