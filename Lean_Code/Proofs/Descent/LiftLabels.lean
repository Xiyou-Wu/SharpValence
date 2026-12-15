import Lean_Code.Proofs.Descent.Actual
import Lean_Code.Foundations.Combinatorics.Recenter

/-! All cells of a shellable stage have the same component index.
Its lifted vertices have the actual wall labels, in the chosen numbering. -/
noncomputable section
namespace CFMPA.Descent.Actual
open CFMP7 CFMP7.Assembly CFMP7.Combinatorics CFMP7.Combinatorics.Component
  CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower CFMP7.Ball
  CFMP7.Winding.Relative Finset
open scoped Classical

variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}

theorem stage_labels (r : Relabel P (Glue.pairing Q)) {b : T} (src : Stage Q)
    (h : ∀ c : src.Cell, idx (src.tag c) = b) :
    ∃ f : src.V → ↥(Labels r b), (∀ x, (f x).val = src.liftVertex x) ∧
      ∀ c i, f (src.verts c (r.σ (base (⟨src.tag c,h c⟩ : Members Q b)) i)) =
        label r ⟨src.tag c,h c⟩ i := by
  have mem (x : src.V) : src.liftVertex x ∈ Labels r b := by
    obtain ⟨c,k,rfl⟩ := src.corner_exists x
    let j : Members Q b := ⟨src.tag c,h c⟩
    obtain ⟨i,rfl⟩ := (r.σ (base j)).surjective k
    exact ⟨(j,i),(src.liftVertex_verts c _).symm⟩
  exact ⟨fun x => ⟨_,mem x⟩,fun _ => rfl,fun c _ => Subtype.ext (src.liftVertex_verts c _)⟩

theorem stage_index (src : Stage Q) (c d : src.Cell) :
    idx (src.tag d) = idx (src.tag c) := by
  let f (z : Tet src.V) := idx (src.paint.dye z).tag
  let uniform (s : Ball.Complex src.V) :=
    ∀ a ∈ s.blocks, ∀ b ∈ s.blocks, f a = f b
  have push {old new : Ball.Complex src.V} {cell : Tet src.V} {x y z w : src.V}
      (sub : new.blocks ⊆ src.ball.blocks) (hb : new.blocks = insert cell old.blocks)
      (hr : Set.range cell = {x,y,z,w}) (ho : outer old x y z)
      (ih : old.blocks ⊆ src.ball.blocks → uniform old) : uniform new := by
    obtain ⟨xy,xz,yz,other,mem,points⟩ := ho.1
    unfold uniform
    rw [hb] at sub ⊢
    have oldU := ih ((subset_insert _ _).trans sub)
    have h (a) (ha : a ∈ insert cell old.blocks) : f a = f other := by
      rcases mem_insert.mp ha with rfl|hm
      · by_cases eq : a = other
        · rw [eq]
        obtain ⟨side,adj⟩ := src.neighbor_of_face
          (a := ⟨a,sub ha⟩) (b := ⟨other,sub (mem_insert_of_mem mem)⟩)
          (fun e => eq (congrArg Subtype.val e)) xy xz yz
          (by simp [Triple,contains,hr]) points
        exact (idx_cross _).symm.trans (congrArg idx (src.across adj).1)
      exact oldU _ hm _ mem
    exact fun a ha b hb' => (h a ha).trans (h b hb').symm
  have allU (s : Ball.Complex src.V) (hs : Shellable s) :
      s.blocks ⊆ src.ball.blocks → uniform s := by
    induction hs with
    | single hb => simp [uniform,hb]
    | cap _ ho _ hb hr ih => exact fun sub => push sub hb hr ho ih
    | hinge _ ho _ _ hb hr _ ih => exact fun sub => push sub hb hr ho ih
  exact allU src.ball src.shell (by rfl) _ d.property _ c.property

end CFMPA.Descent.Actual
