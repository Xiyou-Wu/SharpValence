import Lean_Code.Foundations.Geometry.ExternalCore
import Lean_Code.Foundations.Descent.HausdorffVolume

noncomputable section
namespace CFMP7.External
open Realization Spec Kernel

private theorem pull_chart {Space Model : Type} [MetricSpace Space] [MetricSpace Model]
    (back : Space ≃ᵢ Model) {edge : Set Space} {origin : Set Model}
    (onEdge : ∀ pt, pt ∈ edge ↔ back pt ∈ origin) (pt : Space)
    (chart : LocalChart origin (back pt)) : LocalChart edge pt := by
  obtain ⟨rad, coord, pos, center, bij, plane, lengths⟩ := chart
  have ball : Set.BijOn back (Metric.ball pt rad) (Metric.ball (back pt) rad) := by
    rw [← back.image_ball]
    exact back.injective.injOn.bijOn_image
  refine ⟨rad, coord ∘ back, pos, center, ?_, ?_, ?_⟩
  · rw [onEdge pt]
    exact bij.comp ball
  · intro other mem
    rw [onEdge other, onEdge pt]
    exact plane _ (ball.mapsTo mem)
  · intro left first right second
    rw [← back.dist_eq left right]
    exact lengths _ (ball.mapsTo first) _ (ball.mapsTo second)

private theorem pull_volume {Space Model : Type} [MetricSpace Space] [MetricSpace Model]
    (back : Space ≃ᵢ Model) (finite : FiniteVolume Model) : FiniteVolume Space := by
  obtain ⟨bound, cover⟩ := finite
  refine ⟨bound, fun eps pos => ?_⟩
  obtain ⟨count, center, rad, small, covers, cost⟩ := cover eps pos
  refine ⟨count, back.symm ∘ center, rad, small, ?_, cost⟩
  intro pt
  obtain ⟨idx, mem⟩ := covers (back pt)
  refine ⟨idx, ?_⟩
  rw [Metric.mem_ball, ← back.dist_eq, Function.comp_apply, back.apply_symm_apply]
  exact Metric.mem_ball.mp mem

namespace Presentation
variable {Tiles Space : Type} [TopologicalSpace Space] [T2Space Space]
  {pairing : Pairing Tiles} {source target : Tiles → Gram}
  {cut : Compatible pairing target} {proj : Pieces target → Space}
  (data : Presentation cut proj)

section
variable [Finite Tiles]

def Transfer (glue : Compatible pairing source) : Prop :=
  let forward := data.marked glue
  (∀ rep, forward (Quot.mk (Seam glue) rep) = proj (overall source target rep)) ∧
  (∀ pt, forward pt ∈ rim proj ↔ pt ∈ boundary glue) ∧
  ∃ (original : MetricSpace (Glued glue)) (external : MetricSpace Space),
    metricTopology original = (inferInstance : TopologicalSpace (Glued glue)) ∧
    LocalPieces glue original ∧
    metricTopology external = (inferInstance : TopologicalSpace Space) ∧
    (letI := original
     letI := external
     Isometry forward ∧ CompleteSpace Space ∧ FiniteVolume Space ∧ FiniteHausdorff Space ∧
     (∀ pt, LocalChart (rim proj) pt) ∧
     ∀ (tile : Tiles) (rep : Piece (source tile)),
       ∃ patch : Set (Piece (source tile)), IsOpen patch ∧ rep ∈ patch ∧
         ∀ left ∈ patch, ∀ right ∈ patch,
           Real.cosh (dist (proj (overall source target ⟨tile, left⟩))
             (proj (overall source target ⟨tile, right⟩))) =
               distCosh (source tile) left.val right.val)

theorem transfer {glue : Compatible pairing source} (atlas : Atlas glue) : data.Transfer glue := by
  obtain ⟨original, top, pieces, complete, volume, charts⟩ := atlas
  let forward := data.marked glue
  let external := MetricSpace.induced forward.symm forward.symm.injective original
  have agree : metricTopology external = (inferInstance : TopologicalSpace Space) := by
    change TopologicalSpace.induced forward.symm (metricTopology original) = _
    rw [top]
    exact forward.symm.induced_eq
  have edge (pt : Space) : pt ∈ rim proj ↔ forward.symm pt ∈ boundary glue := by
    rw [← data.marked_boundary glue]
    change _ ↔ forward (forward.symm pt) ∈ rim proj
    rw [forward.apply_symm_apply]
  letI := original
  letI := external
  let back : Space ≃ᵢ Glued glue :=
    { toEquiv := forward.symm.toEquiv
      isometry_toFun := MetricSpace.isometry_induced forward.symm forward.symm.injective }
  have iso : Isometry forward := back.symm.isometry
  have finite := pull_volume back volume
  refine ⟨data.marked_mk glue, data.marked_boundary glue, original, external, top, pieces, agree,
    iso, back.completeSpace_iff.mpr complete, finite, finite.finite_hausdorff,
    fun pt => pull_chart back edge pt (charts _), ?_⟩
  intro tile rep
  obtain ⟨patch, opened, mem, lengths⟩ := pieces tile rep
  refine ⟨patch, opened, mem, fun left first right second => ?_⟩
  change Real.cosh (dist (forward (point glue tile left)) (forward (point glue tile right))) = _
  rw [iso.dist_eq]
  exact lengths left first right second

end

variable [Fintype Tiles]

def RealizedOn : Prop :=
  ∃ (length : Edge pairing → ℝ) (closed : Closed pairing length),
    let glue := gramOf_compatible (edgeMap pairing) length closed.pos
    Marked glue ∧ Atlas glue ∧ data.Transfer glue

theorem of_realized (realized : Realized pairing) : data.RealizedOn := by
  obtain ⟨length, closed, labels, atlas⟩ := realized
  exact ⟨length, closed, labels, atlas, data.transfer atlas⟩

theorem full_external [Nonempty Tiles] (full : Full) (orient : Orientable pairing)
    (degree : Seven pairing) : data.RealizedOn :=
  data.of_realized (full Tiles pairing orient degree)

end Presentation
end CFMP7.External
