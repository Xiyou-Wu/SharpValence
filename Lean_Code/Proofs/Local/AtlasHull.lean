import Lean_Code.Proofs.Local.Valences
import Lean_Code.Proofs.Descent.Connected

/-! R2 §12. Transfer development to the actual metric topology of a
connected geometric triangulation. No hypothesis on valence, orientation,
or intrinsic distances enters this transfer. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMPA.Descent

def DevelopsAtlas :=
  ∀ {Y : Type} [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y] {bd : Set Y},
    bd.Nonempty → (∀ y, LocalChart bd y) →
    ∃ (W : Type) (n : W → V4) (p : wallRegion n → Y),
      WallNormals n ∧ IsCoveringMap p ∧ Function.Surjective p ∧
      (∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
        Real.cosh (dist (p y) (p z)) = -lorentz y.val.val z.val.val) ∧
      (∀ x, p x ∈ bd ↔ ∃ w, x.val ∈ plane (n w))

private theorem transfer_metric (de : DevelopsAtlas) {Y : Type} [t : TopologicalSpace Y]
    [CompactSpace Y] [ConnectedSpace Y] {bd : Set Y} (hb : bd.Nonempty)
    (d : MetricSpace Y) (ht : metricTopology d = t)
    (h : letI := d; ∀ y, LocalChart bd y) :
    ∃ (W : Type) (n : W → V4) (p : wallRegion n → Y),
      WallNormals n ∧ IsCoveringMap p ∧ Function.Surjective p ∧
      (∀ x, x.val ∈ frontier (wallRegion n) ↔ p x ∈ bd) ∧
      (∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
        Real.cosh (@dist _ d.toDist (p y) (p z)) = -lorentz y.val.val z.val.val) := by
  subst t
  letI : MetricSpace Y := d
  obtain ⟨W,n,p,hn,hp,onto,hd,hh⟩ := de hb h
  exact ⟨W,n,p,hn,hp,onto,fun x => by rw [hn.frontier,Set.mem_iUnion,hh x],hd⟩

variable {T : Type} [Finite T] [Nonempty T] {P : Pairing T} {A : T → Realization.Gram}

omit [Finite T] in
theorem nonempty_boundary (c : Compatible P A) : (boundary c).Nonempty := by
  let t := Classical.arbitrary T
  have H := corner_mem (A t) (by decide : (0 : Idx) ≠ 1)
  exact ⟨_,t,⟨_,H.1⟩,0,H.2,rfl⟩

theorem chamber_from_atlas (de : DevelopsAtlas)
    (conn : PreconnectedSpace (Kernel.FixedCore P)) (c : Compatible P A) (ord : ∀ t, Ordinary (A t))
    (d : MetricSpace (Glued c)) (ht : metricTopology d = (inferInstance : TopologicalSpace (Glued c)))
    (blocks : LocalPieces c d) (chart : letI := d; ∀ y, LocalChart (boundary c) y) :
    ∃ (W : Type) (n : W → V4) (p : wallRegion n → Glued c), Chamber c d n p := by
  letI : CompactSpace (Glued c) := glued_compact c
  have hb := nonempty_boundary c
  haveI : PreconnectedSpace (Glued c) :=
    PathMetric.preconnected_of_face c ((PathMetric.core_preconnected_iff P).mp conn)
  haveI : ConnectedSpace (Glued c) := { toNonempty := hb.to_type }
  obtain ⟨W,n,p,hn,hp,onto,hh,hd⟩ := transfer_metric de hb d ht chart
  exact ⟨W,n,p,hn,hp,onto,hh,hd,blocks,ord⟩

def ActualCanonical (c : Compatible P A) : Prop :=
  ∃ (d : MetricSpace (Glued c)), metricTopology d = (inferInstance : TopologicalSpace (Glued c)) ∧
    ∃ (W : Type) (n : W → V4) (p : wallRegion n → Glued c)
      (g : Chamber c d n p), Decomposes n g.hn g.tile

theorem from_atlas (de : DevelopsAtlas) (conn : PreconnectedSpace (Kernel.FixedCore P))
    (c : Compatible P A) (ord : ∀ t, Ordinary (A t)) (h : Atlas c)
    (pos : ∀ t, Tilt.Positive (A t)) : ActualCanonical c := by
  obtain ⟨d,ht,blocks,_,_,chart⟩ := h
  obtain ⟨W,n,p,g⟩ := chamber_from_atlas de conn c ord d ht blocks chart
  exact ⟨d,ht,W,n,p,g,g.decomposition pos⟩

end CFMPA.Kojima
