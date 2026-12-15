import Lean_Code.Proofs.Hessian.DirDeck
import Lean_Code.Proofs.Hessian.Surface

/-! The target of a connected upper half-plane covering has a surface
atlas. Surjectivity follows even though the covering definition allows
components with empty fiber. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Set Topology

variable {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y]
    (p : XY → Y) (hp : IsCoveringMap (fun x : H => p x.val))

include hp in
theorem cover_surjective : Function.Surjective (fun x : H => p x.val) := by
  let f := fun x : H => p x.val
  have hc : IsClopen (range f) := ⟨cover_closed hp,hp.isOpenMap.isOpen_range⟩
  exact range_eq_univ.mp (hc.eq_univ ⟨_,⟨⟨(0,1),zero_lt_one⟩,rfl⟩⟩)

include hp in
theorem cover_atlas : CFMPA.Sharp.SurfaceAtlas Y := by
  have ho : IsOpen {z : XY | 0 < z.2} := isOpen_lt continuous_const continuous_snd
  have hl := (Homeomorph.finTwoArrow (X := ℝ)).symm.isLocalHomeomorph.comp
    ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  intro y
  obtain ⟨z,rfl⟩ := cover_surjective p hp y
  obtain ⟨e,he,eq⟩ := hp.isLocalHomeomorph z
  obtain ⟨u,hu,_⟩ := hl z
  refine ⟨e.symm.trans u,?_⟩
  rw [eq,OpenPartialHomeomorph.trans_source]
  exact ⟨e.map_source he,show e.symm (e z) ∈ u.source by rwa [e.left_inv he]⟩

end CFMPA.Dir
