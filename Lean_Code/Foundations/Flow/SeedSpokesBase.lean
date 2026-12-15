import Lean_Code.Foundations.Flow.RiseDisplay
import Lean_Code.Foundations.Flow.SingleNextSite
import Lean_Code.Foundations.Combinatorics.SeedStar

noncomputable section
namespace CFMP7.Flow.ShellRoute.SeedSpokes
open Ball Combinatorics Combinatorics.StepTower Wave Spokes Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {P : Realization.Pairing T}
  {src prev : Stage Q} {x y : src.V} {marks : Fin 7 → src.V}

structure Seed (src prev : Stage Q) (x y : src.V) (marks : Fin 7 → src.V) where
  large : ∀ axis, 7 ≤ target Q axis
  inside : inner src.ball x y
  inj : Function.Injective marks
  faces : ∀ idx, face src.ball x y (marks idx)
  first : prev.V
  last : prev.V
  star : SeedStar.Single prev.ball first last
  axis : src.Follows prev x y first last

theorem single (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (inside : inner src.ball x y) (inj : Function.Injective marks)
    (faces : ∀ idx, face src.ball x y (marks idx)) : ∃ prev, Nonempty (Seed src prev x y marks) := by
  obtain ⟨block,mem,left,right⟩ := inside.2.1
  let home : src.Cell := ⟨block,mem⟩
  have one := src.verts_num home (show x ∈ Set.range home.val from left)
  have two := src.verts_num home (show y ∈ Set.range home.val from right)
  have ne : src.num home x ≠ src.num home y := fun eq =>
    inside.1 (one.symm.trans ((congrArg (src.verts home) eq).trans two))
  obtain ⟨prev,base,tag,straight,star⟩ := SeedStar.single seven rel (src.tag home) ne
  have pair := Stage.Follows.of_tag tag.symm ne
  rw [one,two,straight] at pair
  exact ⟨prev,⟨⟨high seven rel,inside,inj,faces,_,_,star,pair⟩⟩⟩

namespace Seed
variable (seed : Seed src prev x y marks)

include seed in
theorem seen : x ∈ prev.overlap src ∧ y ∈ prev.overlap src :=
  ⟨⟨_,seed.axis.lifts.1.symm⟩,⟨_,seed.axis.lifts.2.symm⟩⟩

include seed in
theorem covers {point : src.V} (tri : face src.ball x y point) : point ∈ prev.overlap src := by
  obtain ⟨_,_,_,block,mem,ends,hit⟩ := tri
  exact (seed.axis.swap.transfers seed.large seed.star.axis).covered ⟨⟨block,mem⟩,ends,hit⟩

include seed in
theorem overlap : x ∈ prev.overlap src ∧ y ∈ prev.overlap src ∧ ∀ idx, marks idx ∈ prev.overlap src :=
  ⟨seed.seen.1,seed.seen.2,fun idx => seed.covers (seed.faces idx)⟩

theorem panel (idx : Fin 7) : face prev.ball seed.first seed.last (prev.recenter src (marks idx)) := by
  obtain ⟨ne,one,two,block,mem,ends,hit⟩ := seed.faces idx
  obtain ⟨cell,pair,point⟩ := (seed.axis.swap.transfers seed.large seed.star.axis).maps
    (show marks idx ∈ src.edgeStar x y from ⟨⟨block,mem⟩,ends,hit⟩)
  have inj := prev.recenter_injOn src seed.large
  have eq := seed.axis.swap.ends seed.large
  refine ⟨seed.axis.swap.ne,?_,?_,_,cell.property,pair,point⟩
  · rw [← eq.1]
    exact fun he => one (inj seed.seen.1 (seed.overlap.2.2 idx) he)
  rw [← eq.2]
  exact fun he => two (inj seed.seen.2 (seed.overlap.2.2 idx) he)

include seed in
theorem pole (side : Fin 2) : root x y side ∈ prev.overlap src := by
  unfold root
  split
  · exact seed.seen.1
  exact seed.seen.2

include seed in
theorem spoke (side : Spokes.I) : SeedStar.Front prev.ball
    (prev.recenter src (root x y side.2)) (prev.recenter src (marks side.1)) 2 := by
  have pair := seed.star.spokes prev.ok prev.long (seed.panel side.1)
  have eq := seed.axis.swap.ends seed.large
  unfold root
  split
  · rw [eq.1]; exact pair.1
  rw [eq.2]; exact pair.2.flip

include seed in
theorem active (side : Spokes.I) (mem : side ∈ activeSpokes src.ball x y marks) :
    inner src.ball (root x y side.2) (marks side.1) ∧
    src.Follows prev (root x y side.2) (marks side.1)
      (prev.recenter src (root x y side.2)) (prev.recenter src (marks side.1)) := by
  have act : inner src.ball (root x y side.2) (marks side.1) := by
    have hit := (mem_filter.mp mem).2
    unfold left right at hit
    unfold root
    split_ifs at hit ⊢
    · exact hit
    exact inner_swap hit
  have tri := seed.panel side.1
  have pair : Wave.Edge prev.ball (prev.recenter src (root x y side.2))
      (prev.recenter src (marks side.1)) := by
    have eq := seed.axis.swap.ends seed.large
    unfold root
    split
    · rw [eq.1]; exact Wave.front (Curvature.edge_symm tri)
    rw [eq.2]; exact Wave.front (Wave.turn tri)
  exact ⟨act,Stage.Follows.of_lifts seed.large act pair.2
    (prev.lift_recenter src (seed.pole side.2)).symm
    (prev.lift_recenter src (seed.overlap.2.2 side.1)).symm⟩

end Seed
end CFMP7.Flow.ShellRoute.SeedSpokes
