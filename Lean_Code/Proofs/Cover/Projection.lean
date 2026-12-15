import Lean_Code.Proofs.Cover.Layers

/-! R2 §3. Transfer of labels, incidences and current valence from each
constructed generation to the original, possibly unorientable pairing. -/
noncomputable section
namespace CFMPA.Cover.Layers
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.StepTower CFMP7.Realization CFMP7.Spec
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A)) {src dst : Stage A}

def tet (c : src.Cell) := (Component.mark A).label (src.tag c)
def vert (c : src.Cell) (j : Idx) := src.verts c (r.σ (tet c) j)

theorem vert_inj (c : src.Cell) : Function.Injective (vert r c) :=
  (src.simple c).comp (r.σ (tet c)).injective

theorem vert_range (c : src.Cell) : Set.range (vert r c) = Set.range c.val :=
  ((r.σ (tet c)).surjective.range_comp (src.verts c)).trans (src.verts_range c)

theorem tet_lift (g : Stage.Link src dst) (c : src.Cell) : tet (g.lift c) = tet c :=
  congrArg (Component.mark A).label (g.tag_lift c)

theorem vert_lift (g : Stage.Link src dst) (c : src.Cell) (j : Idx) :
    vert r (g.lift c) j = g.inc (vert r c j) := by
  rw [vert,tet_lift,g.verts_lift]; rfl

theorem mate_exists (g : Stage.Link src dst) (c : src.Cell) (i : Idx) :
    ∃ b : dst.Cell, g.lift c ≠ b ∧ tet b = (Q P).mate (tet c) i ∧
      ∀ j, j ≠ i → g.inc (vert r c j) = vert r b (P.label (tet c).1 i j) := by
  obtain ⟨b,ne,eq,pts⟩ := g.neighbor c (r.σ (tet c) i)
  have he : tet b = (Q P).mate (tet c) i :=
    (congrArg (Component.mark A).label eq.symm).trans (r.same (tet c) i).1
  refine ⟨b,ne,he,fun j ji => ?_⟩
  have H := pts _ ((r.σ (tet c)).injective.ne ji)
  rw [(Component.mark A).transport] at H
  refine H.trans (congrArg (dst.verts b) ?_)
  rw [he]
  exact (r.same (tet c) i).2 j

theorem degree_target (hf : NoFlip P) (e : Flags.Edge (restricted A)) :
    target A e = degree P (proj P ((Component.mark A).down r e)) := by
  rw [← degree_eq P hf]
  let a := (Component.mark A).down r e
  have H : (Component.mark A).projEdge e = Oriented.equiv A (r.equiv a) :=
    ((Marking.baseEquiv r).apply_symm_apply _).symm
  rw [target,H,← Oriented.degree_eq,r.degree_eq]

theorem valence_base (hf : NoFlip P) (c : src.Cell) {j k : Idx} (jk : j ≠ k)
    (hi : Ball.inner src.ball (vert r c j) (vert r c k)) :
    valence src.ball (vert r c j) (vert r c k) =
      degree P (read P ((tet c).1, Glue.index j k)) := by
  let m := Component.mark A
  have hs : m.slot r (src.tag c) (Glue.index j k) =
      Glue.lookup (Flags.edge (restricted A)) (src.tag c) (r.σ (tet c) j) (r.σ (tet c) k) := by
    rw [Marking.slot,r.slot_index _ _ _ jk]
    rfl
  unfold vert
  rw [src.degree_at c hi,← hs,degree_target r hf,Marking.reads]
  rfl

theorem after_one (hf : NoFlip P) (g : Stage.Link src dst) (c : src.Cell) {j k : Idx}
    (jk : j ≠ k) :
    valence dst.ball (g.inc (vert r c j)) (g.inc (vert r c k)) =
      degree P (read P ((tet c).1, Glue.index j k)) := by
  have H := g.inner ((vert_inj r c).ne jk) c.property
    ⟨src.verts_mem c _,src.verts_mem c _⟩
  rw [← vert_lift, ← vert_lift,valence_base r hf _ jk,tet_lift]
  rw [vert_lift,vert_lift]
  exact H

end CFMPA.Cover.Layers
