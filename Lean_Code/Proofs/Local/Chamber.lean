import Lean_Code.Proofs.Local.ReadSeams

/-! A geometric ideal triangulation given on the hyperbolic quotient
of a chamber bounded by totally geodesic walls. Only the local metric,
boundary, and covering data downstairs enter this definition. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
variable {T I : Type} {P : Pairing T} {A : T → Realization.Gram} {n : I → V4}
  {c : Compatible P A} {d : MetricSpace (Glued c)} {p : wallRegion n → Glued c}

structure Chamber (c : Compatible P A) (d : MetricSpace (Glued c)) (n : I → V4)
    (p : wallRegion n → Glued c) : Prop where
  hn : WallNormals n
  cover : IsCoveringMap p
  onto : Function.Surjective p
  bd : ∀ x, x.val ∈ frontier (wallRegion n) ↔ p x ∈ boundary c
  metric : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
    Real.cosh (@dist _ d.toDist (p y) (p z)) = -lorentz (vec y) (vec z)
  blocks : LocalPieces c d
  ordinary : ∀ t, Ordinary (A t)

structure BlockLift (c : Compatible P A) (p : wallRegion n → Glued c) where
  base : T
  f : Piece (A base) → wallRegion n
  cont : Continuous f
  proj : ∀ x, p (f x) = point c base x

namespace Chamber
variable (h : Chamber c d n p)

include h in
theorem metric_lift (j : BlockLift c p) (x : Piece (A j.base)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
    -lorentz (vec (j.f y)) (vec (j.f z)) = distCosh (A j.base) y.val z.val := by
  obtain ⟨U,hu,um⟩ := h.metric (j.f x)
  obtain ⟨V,ho,hx,vm⟩ := h.blocks j.base x
  refine ⟨j.f ⁻¹' U ∩ V,inter_mem (j.cont.continuousAt hu) (ho.mem_nhds hx),?_⟩
  intro y hy z hz
  rw [← um _ hy.1 _ hz.1,j.proj,j.proj]
  exact vm y hy.2 z hz.2

include h in
theorem boundary_lift (j : BlockLift c p) (x : Piece (A j.base)) :
    (j.f x).val ∈ frontier (wallRegion n) ↔ ∃ i, row (A j.base) x.val i = 0 := by
  rw [h.bd,j.proj,point_boundary]

theorem corner_zero {i j k : Idx} (G : Realization.Gram) (ji : j ≠ i) (ki : k ≠ i) :
    corner G j k i = 0 := by
  simp [corner,scale,Realization.ray,Ne.symm ji,Ne.symm ki]

theorem shared_label (hn : WallNormals n) (a b : Tile n) (i : Idx)
    (σ : Equiv.Perm Idx) (m : Matches a.A b.A i σ)
    (h : ∀ x : Face a.A i,
      a.point hn ⟨x.val,x.property.1⟩ =
      b.point hn ⟨(m.faceEquiv x).val,(m.faceEquiv x).property.1⟩)
    (j : Idx) (ji : j ≠ i) : b.label (σ j) = a.label j := by
  obtain ⟨k,ki,kj⟩ := (show ∀ i j : Idx, ∃ k : Idx, k ≠ i ∧ k ≠ j by decide) i j
  let x : Face a.A i := ⟨_,(corner_mem a.A kj.symm).1,corner_zero a.A ji ki⟩
  let u : Piece a.A := ⟨x.val,x.property.1⟩
  let v : Piece b.A := ⟨(m.faceEquiv x).val,(m.faceEquiv x).property.1⟩
  have ha : a.point hn u ∈ plane (n (a.label j)) :=
    (a.mem_plane hn u _).mpr ⟨j,rfl,(corner_mem _ kj.symm).2⟩
  have hb : b.point hn v ∈ plane (n (b.label (σ j))) := by
    refine (b.mem_plane hn v _).mpr ⟨_,rfl,?_⟩
    change row b.A (move σ (corner a.A j k)) (σ j) = 0
    rw [m.move_corner ji ki]
    exact (corner_mem _ (σ.injective.ne kj.symm)).2
  rw [show a.point hn u = b.point hn v from h x] at ha
  by_contra ne
  exact Set.disjoint_left.mp (hn.boundary.1 ne) hb ha

end Chamber
end CFMPA.Kojima
