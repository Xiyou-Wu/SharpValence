import Lean_Code.Foundations.Combinatorics.StoneOrbit

noncomputable section
namespace CFMP7.Combinatorics.StepTower
open Flags Ball Filter Finset Winding.Relative
open scoped Classical

private theorem propagate {V : Type} {src : Ball.Complex V} (shell : Shellable src)
    (test : Tet V → Prop)
    (agree : ∀ a ∈ src.blocks, ∀ b ∈ src.blocks, ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      Triple a x y z → Triple b x y z → (test a ↔ test b)) :
    ∀ a ∈ src.blocks, ∀ b ∈ src.blocks, test a ↔ test b := by
  have attach {old new : Ball.Complex V} {cell : Tet V} {x y z w : V}
      (sub : new.blocks ⊆ src.blocks) (hb : new.blocks = insert cell old.blocks)
      (hr : Set.range cell = {x,y,z,w}) (ho : outer old x y z)
      (prev : old.blocks ⊆ src.blocks → ∀ a ∈ old.blocks, ∀ b ∈ old.blocks, test a ↔ test b) :
      ∀ a ∈ new.blocks, ∀ b ∈ new.blocks, test a ↔ test b := by
    obtain ⟨xy,xz,yz,other,mem,points⟩ := ho.1
    rw [hb] at sub ⊢
    have all := prev ((subset_insert _ _).trans sub)
    have common (a) (ha : a ∈ insert cell old.blocks) : test a ↔ test other := by
      rcases mem_insert.mp ha with rfl|hm
      · exact agree _ (sub ha) _ (sub (mem_insert_of_mem mem)) x y z xy xz yz
          (by simp [Triple,contains,hr]) points
      exact all _ hm _ mem
    exact fun a ha b hb => (common a ha).trans (common b hb).symm
  suffices ∀ smaller : Ball.Complex V, Shellable smaller → smaller.blocks ⊆ src.blocks →
      ∀ a ∈ smaller.blocks, ∀ b ∈ smaller.blocks, test a ↔ test b from this src shell (by rfl)
  intro smaller hs
  induction hs with
  | single hb => simp [hb]
  | cap _ ho _ hb hr ih => exact fun sub => attach sub hb hr ho ih
  | hinge _ ho _ _ hb hr _ ih => exact fun sub => attach sub hb hr ho ih

variable {T : Type} [Fintype T] {Q : Pairing T} {base : T}

theorem Stage.neighbor_of_face (src : Stage Q) {a b : src.Cell} (ne : a ≠ b)
    {x y z : src.V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (first : Triple a.val x y z) (second : Triple b.val x y z) :
    ∃ side, src.Neighbors a b side := by
  obtain ⟨⟨hx,hy⟩,hz⟩ := first
  rw [← src.verts_range] at hx hy hz
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨k,rfl⟩ := hz
  have pick : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ∃ side, ∀ idx, idx ≠ side →
      idx = i ∨ idx = j ∨ idx = k := by decide
  obtain ⟨side,hit⟩ := pick i j k (fun eq => xy (congrArg _ eq)) (fun eq => xz (congrArg _ eq))
    (fun eq => yz (congrArg _ eq))
  refine ⟨side,ne,fun idx hi => ?_⟩
  rcases hit _ hi with rfl|rfl|rfl
  · exact second.1.1
  · exact second.1.2
  exact second.2

namespace Chain
variable (seq : Chain Q base)

theorem connected (n : ℕ) (left right : (seq.stage n).Cell) :
    Gallery seq.pairing (seq.rock n left) (seq.rock n right) := by
  let src := seq.stage n
  let test (cell : Tet src.V) := ∀ mem : cell ∈ src.ball.blocks,
    Gallery seq.pairing (seq.rock n left) (seq.rock n ⟨cell,mem⟩)
  have all := propagate src.shell test (by
    intro a ha b hb x y z xy xz yz first second
    by_cases he : a = b
    · rw [he]
    obtain ⟨side,near⟩ := src.neighbor_of_face (a := ⟨a,ha⟩) (b := ⟨b,hb⟩)
      (fun eq => he (congrArg Subtype.val eq)) xy xz yz first second
    have adj : Gallery seq.pairing (seq.rock n ⟨a,ha⟩) (seq.rock n ⟨b,hb⟩) := by
      have eq := seq.touch_unique (seq.contact (seq.rock n ⟨a,ha⟩,side)) (seq.touch_iff.mpr near)
      exact eq ▸ (Gallery.step (P := seq.pairing) (a := seq.rock n ⟨a,ha⟩) .start side)
    exact ⟨fun h _ => (h ha).trans adj,fun h _ => (h hb).trans adj.symm⟩)
  exact (all _ left.property _ right.property).mp (fun _ => .start) right.property

theorem tag_injective (n : ℕ) : Function.Injective (seq.stage n).tag := by
  intro a b eq
  apply seq.rock_inj
  exact Component.no_extra_identifications seq.down seq.unbranched seq.sheets (fun _ => rfl)
    (seq.connected n a b) eq

end Chain
end CFMP7.Combinatorics.StepTower
