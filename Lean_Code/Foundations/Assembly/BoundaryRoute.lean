import Lean_Code.Foundations.Assembly.Disks
import Lean_Code.Foundations.Combinatorics.GrowingTower
import Lean_Code.Foundations.Descent.BoundaryRigid
import Lean_Code.Foundations.Geometry.OrientationLine
import Lean_Code.Foundations.Geometry.AffineCore
import Lean_Code.Foundations.Descent.HausdorffVolume

noncomputable section
namespace CFMP7
open Assembly Spec Combinatorics

/-- Both uses of rigidity can be restricted to the ideal boundary. -/
theorem marked_pair_of_boundary (pack : Winding.EuclideanPacking)
    (layers : Flow.AvailableLayers) (movie : Movies) (rad : Radial)
    (windows : WindowsExist) (en : EndsExist)
    (rig : BoundaryRigidity) (glue : Gluing) : Spec.Full ∧ Spec.Partial := by
  suffices hh : Spec.Full from ⟨hh,partial_of_full hh⟩
  intro T _ _ P o h7
  obtain ⟨k,s,hs,he⟩ := towers_of_canonical (exhausts_of_windows windows) en T P o h7
  letI := k.count
  letI := Marking.countable_edges k.R
  obtain ⟨L,hL⟩ := k.up.stages_of_exhaustion s (Winding.packing_of_euclidean pack)
    (sources rad layers Ball.frames_exist movie diskCharts) hs
  obtain ⟨l,hl,_⟩ := k.up.limit_data h7 hL
  obtain ⟨d,_,hd,hc⟩ := k.up.common_of_invariant hl
    (invariant_of_boundary rig (he l hl))
  exact realized_of_development hc (develops_of_boundary rig (glue T P o h7 d hd hc))

theorem full_cutoff (full : Spec.Full) {T : Type} [Fintype T] [Nonempty T]
    (P : Realization.Pairing T) (o : Orientation.RegularOrientation P) (h7 : Seven P)
    {a : ℝ} (ha : 1/2 < a) (hb : a < 1) :
    ∃ (X : Edge P → ℝ) (s : Closed P X),
      let c := Realization.gramOf_compatible (Spec.edgeMap P) X s.pos
      let k := Kernel.cutoff_compatible ha hb P
      Marked c ∧ Atlas c ∧
      (∃ f : Realization.Glued c ≃ₜ Realization.Glued k,
        (∀ x, f (Quot.mk (Realization.Seam c) x) =
          Quot.mk (Realization.Seam k) (Kernel.overall _ _ x)) ∧
        ∀ z, f z ∈ boundary k ↔ z ∈ boundary c) ∧
      ∃ m : MetricSpace (Realization.Glued c),
        metricTopology m = (inferInstance : TopologicalSpace (Realization.Glued c)) ∧
        LocalPieces c m ∧ @FiniteHausdorff (Realization.Glued c) m := by
  obtain ⟨X,s,hm,hc⟩ := full T P ((Orientation.regular_iff_orientable P).mp o) h7
  exact ⟨X,s,hm,hc,Kernel.marked_cutoff ha hb _,hc.finite_hausdorff⟩

end CFMP7
