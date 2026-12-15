import Lean_Code.Proofs.Descent.ChamberLift
import Lean_Code.Proofs.Descent.Connected

/-! R2 §7. Identify the straightened image for each lift of each
labelled block. Coordinates in the four normal vectors determine the
entire straightening, including all side faces and truncation triangles. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
variable {W U : Type} {n : W → V4} {m : U → V4}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {p : wallRegion n → X} {q : wallRegion m → Y} {d : X → X → ℝ} {e : Y → Y → ℝ}

def blockLift (hn : WallNormals n) (a : Tile n) (x : Piece a.A) : wallRegion n :=
  ⟨_,a.mem hn x⟩

theorem blockLift_cont (hn : WallNormals n) (a : Tile n) : Continuous (blockLift hn a) :=
  ((a.F.continuous_of_finiteDimensional.comp
    (Hyperbolic.continuous_normalize a.A)).subtype_mk _).subtype_mk _

def StraightImages (hm : WallNormals m) (q : wallRegion m → Y)
    (A : Realization.Gram) (f F : Piece A → Y) : Prop :=
  (∃ h : Piece A → wallRegion m, Continuous h ∧ ∀ z, q (h z) = f z) ∧
  ∀ h : Piece A → wallRegion m, Continuous h → (∀ z, q (h z) = f z) →
    ∃ b : Tile m, b.A = A ∧ (∀ z i, (h z).val ∈ plane (m (b.label i)) ↔ row A z.val i = 0) ∧
      ∀ (z : Piece A) (y : Piece b.A), z.val = y.val → F z = q (blockLift hm b y)

private theorem plane_label (hn : WallNormals n) (a : Tile n) (z : Piece a.A) (i : Idx) :
    (blockLift hn a z).val ∈ plane (n (a.label i)) ↔ row a.A z.val i = 0 := by
  rw [blockLift,a.mem_plane]
  exact ⟨fun ⟨j,hj,h⟩ => (a.inj hj) ▸ h,fun h => ⟨i,rfl,h⟩⟩

theorem Chamber.tile (S : Chamber n p d) (T : Chamber m q e)
    (g r : wallRegion n ≃ₜ wallRegion m) {l : W ≃ U} {L : V4 ≃ₗ[ℝ] V4}
    (h : LinearLift g l L) (hr : ∀ x, L (vec x) = vec (r x))
    (a : Tile n) (b : Tile m) :
    StraightImages T.hn q a.A (q ∘ g ∘ blockLift S.hn a) (q ∘ r ∘ blockLift S.hn a) := by
  let k := g ∘ blockLift S.hn a
  have ck : Continuous k := g.continuous.comp (blockLift_cont _ _)
  refine ⟨⟨k,ck,fun _ => rfl⟩,?_⟩
  intro f cf hf
  let z := PathMetric.sample a.A
  obtain ⟨α,hα,hz⟩ := Family.Deck.transitive T.cover (k z) (f z) (hf z).symm
  haveI : PreconnectedSpace (Piece a.A) :=
    Subtype.preconnectedSpace (PathMetric.block_convex _).isPreconnected
  have eq : α ∘ k = f := T.cover.eq_of_comp_eq (α.continuous.comp ck) cf
    (funext fun x => (hα _).trans (hf x).symm) z hz
  obtain ⟨B,hB,hv⟩ := T.linear b α hα
  choose j hj using fun i => wall_map T.hn T.hn b α B hB hv (l (a.label i))
  let t : Tile m := {
    A := a.A
    F := B.toLinearMap.comp (L.toLinearMap.comp a.F)
    label := j
    col := fun i => by rw [hj,← h.col,a.col]; rfl
    gram := fun x y => (hB _ _).trans ((h.iso _ _).trans (a.gram x y)) }
  refine ⟨t,rfl,?_,?_⟩
  · intro x i
    change lorentz (vec (f x)) (m (j i)) = 0 ↔ _
    rw [← eq,Function.comp_apply,hj,← hv,hB]
    exact (h.plane_iff (a.label i) _).symm.trans (plane_label S.hn a x i)
  intro x y he
  have hh : α (r (blockLift S.hn a x)) = blockLift T.hn t y := by
    apply Subtype.ext; apply Subtype.ext
    change vec (α (r (blockLift S.hn a x))) =
      B (L (a.F (Realization.normalize a.A y.val)))
    rw [← hv,← hr,← he]; rfl
  change q (r _) = _
  rw [← hh,hα]

variable {V : Type} {P : Pairing V} {A : V → Realization.Gram}
    {c : Compatible P A} {D : MetricSpace (Glued c)}
    (M : Family.Weak.Model c D)

theorem chamberOf [Fintype V] : Chamber M.n M.π (@dist _ D.toDist) :=
  ⟨M.hn,M.strict,M.proj.cover,M.proj.onto,M.proj.radial⟩

theorem lift_boundary (x : wallRegion M.n) :
    M.π x ∈ boundary c ↔ ∃ i, x.val ∈ plane (M.n i) := by
  obtain ⟨j,u,hu⟩ := M.cover x.val x.property
  let v : Piece (A (M.base j)) := ⟨u.val,by rw [← M.eq]; exact u.property⟩
  have H := M.proj.marked j u v rfl
  rw [show (⟨_,(M.t j).mem M.hn u⟩ : wallRegion M.n) = x from Subtype.ext hu] at H
  rw [H,point_boundary,← hu]
  have eq (i) : row (A (M.base j)) v.val i = row (M.t j).A u.val i :=
    congrArg (fun G => row G u.val i) (M.eq j).symm
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,((M.t j).mem_plane M.hn u _).mpr ⟨i,rfl,(eq i).symm.trans hi⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨i,_,hi⟩ := ((M.t j).mem_plane M.hn u k).mp hk
    exact ⟨i,(eq i).trans hi⟩

theorem tile_of (t : V) :
    ∃ a : Tile M.n, a.A = A t ∧ Ordinary a.A ∧
      ∀ (x : Piece a.A) (y : Piece (A t)), x.val = y.val →
        M.π (blockLift M.hn a x) = point c t y := by
  obtain ⟨x,hx⟩ := M.proj.onto (point c t (center _))
  obtain ⟨j,u,hu⟩ := M.cover x.val x.property
  let v : Piece (A (M.base j)) := ⟨u.val,by rw [← M.eq]; exact u.property⟩
  have he : t = M.base j := by
    apply center_unique c t _ v
    rw [← hx,← M.proj.marked j u v rfl]
    exact congrArg M.π (Subtype.ext hu.symm)
  subst t
  exact ⟨M.t j,M.eq j,M.ord j,M.proj.marked j⟩

end CFMPA.Descent.Marking
