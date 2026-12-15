import Lean_Code.Proofs.Quant.Frame

/-! Parameterization of the CFMP7 single-star construction by the actual
number of incident tetrahedra. Only the seed is degree dependent.
All subsequent extensions use the existing policy and proofs. -/
noncomputable section
namespace CFMPA.Quant.Star
open CFMP7 CFMP7.Flow CFMP7.Ball Finset
variable {n : ℕ}

open Combinatorics Combinatorics.StepTower Wave ShellRoute
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {P : Realization.Pairing T}
  {src prev : Stage Q} {x y : src.V} {marks : Fin n → src.V}

structure Seed (src prev : Stage Q) (x y : src.V) (marks : Fin n → src.V) where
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

theorem panel (idx : Fin n) : face prev.ball seed.first seed.last (prev.recenter src (marks idx)) := by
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
theorem spoke (side : (Spoke n)) : SeedStar.Front prev.ball
    (prev.recenter src (root x y side.2)) (prev.recenter src (marks side.1)) 2 := by
  have pair := seed.star.spokes prev.ok prev.long (seed.panel side.1)
  have eq := seed.axis.swap.ends seed.large
  unfold root
  split
  · rw [eq.1]; exact pair.1
  rw [eq.2]; exact pair.2.flip

include seed in
theorem active (side : (Spoke n)) (mem : side ∈ activeSpokes src.ball x y marks) :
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

variable {aux : Stage Q}
abbrev count (src : Stage Q) (x y : src.V) (marks : Fin n → src.V) :=
  Fintype.card ↥(activeSpokes src.ball x y marks)

abbrev label (src : Stage Q) (x y : src.V) (marks : Fin n → src.V)
    (key : Fin (count src x y marks)) := (number (activeSpokes src.ball x y marks)).symm key

def legs (src : Stage Q) (x y : src.V) (marks : Fin n → src.V) : Legs src (count src x y marks) :=
  fun key => endpoint (Start.linePairs x y marks (activeSpokes src.ball x y marks) key)

namespace Seed
variable (seed : Seed src prev x y marks)

def site (key : Fin (count src x y marks)) :=
  Expansion.edgeIndex (seed.spoke (label src x y marks key).val).1

theorem unique : Function.Injective seed.site := by
  intro key other eq
  let one := (label src x y marks key).val
  let two := (label src x y marks other).val
  have same : ({prev.recenter src (root x y one.2),prev.recenter src (marks one.1)} : Finset prev.V) =
      {prev.recenter src (root x y two.2),prev.recenter src (marks two.1)} := congrArg Subtype.val eq
  have apart (first second : (Spoke n)) : prev.recenter src (root x y first.2) ≠
      prev.recenter src (marks second.1) := by
    intro he
    have bad := prev.recenter_injOn src seed.large (seed.pole first.2) (seed.overlap.2.2 second.1) he
    unfold root at bad
    split at bad
    · exact (seed.faces second.1).2.1 bad
    exact (seed.faces second.1).2.2.1 bad
  have poleEq : prev.recenter src (root x y one.2) ∈
      ({prev.recenter src (root x y two.2),prev.recenter src (marks two.1)} : Finset prev.V) :=
    same ▸ mem_insert_self _ _
  have markEq : prev.recenter src (marks one.1) ∈
      ({prev.recenter src (root x y two.2),prev.recenter src (marks two.1)} : Finset prev.V) :=
    same ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert,mem_singleton] at poleEq markEq
  have roots := prev.recenter_injOn src seed.large (seed.pole one.2) (seed.pole two.2)
    (poleEq.resolve_right (apart one two))
  have indices := seed.inj (prev.recenter_injOn src seed.large (seed.overlap.2.2 one.1)
    (seed.overlap.2.2 two.1) (markEq.resolve_left (apart two one).symm))
  apply (number (activeSpokes src.ball x y marks)).symm.injective
  refine Subtype.ext (Prod.ext indices ?_)
  change one.2 = two.2
  have ne := seed.inside.1
  unfold root at roots
  split_ifs at roots <;> first | contradiction | exact (ne roots.symm).elim | omega

variable (step : Stage.Rise prev aux)

def chart : Chart step (fun _ : Fin (count src x y marks) => .two .N .N) where
  site := seed.site
  turn := fun _ => false
  unique := seed.unique
  price key := by
    have pair := seed.spoke (label src x y marks key).val
    have price := pair.2
    rcases Expansion.cover pair.1 with ⟨one,two⟩|⟨one,two⟩
    · exact (congrArg₂ (valence prev.ball) one two).symm.trans price
    exact Collar.reverse.trans ((congrArg₂ (valence prev.ball) one two).symm.trans price)

def place : Placed (seed.chart step) (src := src) (legs src x y marks) where
  vertex key dir := prev.recenter src (legs src x y marks key dir)
  along key := (seed.active _ (label src x y marks key).property).2
  inside key := (seed.active _ (label src x y marks key).property).1
  order key := Expansion.cover (seed.spoke (label src x y marks key).val).1

def pick (side : (Spoke n)) : Fin 4 → src.V :=
  if mem : side ∈ activeSpokes src.ball x y marks then
    (seed.chart step).read src (number (activeSpokes src.ball x y marks) ⟨side,mem⟩)
  else fun _ => x

theorem lands (key : Fin (count src x y marks)) :
    seed.pick step (label src x y marks key).val = (seed.chart step).read src key := by
  rw [pick,dif_pos (label src x y marks key).property]
  simp only [label,Subtype.coe_eta,Equiv.apply_symm_apply]

end Seed

open Curvature
namespace Seed
variable (seed : Seed src prev x y marks) (step : Stage.Rise prev aux)

include seed in
theorem axis_face (side : Fin 2) {point : src.V}
    (tri : face src.ball (root x y side) (root y x side) point) : point ∈ prev.overlap src := by
  unfold root at tri
  split at tri
  · exact seed.covers tri
  exact seed.covers (Curvature.swap tri)

theorem distinct (key : Fin (count src x y marks)) : Function.Injective ((seed.chart step).read src key) := by
  have pos (slot : Fin 4) : 0 < fraction (.two .N .N) slot := by
    apply mul_pos (rate_bounds _).1
    apply inv_pos.mpr
    fin_cases slot <;> norm_num [cost,Flow.D,ratio]
  intro first second eq
  have he := ((seed.place step).read_eq seed.large).mp eq
  exact congrArg Prod.snd ((seed.chart step).same_key (first := (key,first)) (second := (key,second))
    (pos first) (pos second) he rfl)

theorem options (key : Fin (count src x y marks)) :
    let side := (label src x y marks key).val
    Options src.ball (root x y side.2) (root y x side.2) (marks side.1) ((seed.chart step).read src key) := by
  intro side
  refine ⟨seed.distinct step key,?_⟩
  intro slot
  have axis := arm_face seed.faces side
  obtain ⟨_,tri,fresh,_⟩ := (seed.place step).read_ok seed.large key slot
  change face src.ball (root x y side.2) (marks side.1) ((seed.chart step).read src key slot) at tri
  constructor
  · apply outside_clear tri
    rintro (eq|edge)
    · apply fresh
      rw [← eq]
      unfold root
      split
      · exact seed.seen.2
      exact seed.seen.1
    exact fresh (seed.axis_face side.2 (Wave.flag (from_long src.long) src.shell (Wave.front axis)
      edge (Wave.front (edge_symm tri))))
  intro rival
  by_cases small : slot < 2
  · obtain ⟨wing,member,hit⟩ := mem_biUnion.mp rival
    obtain ⟨one,back,two⟩ := mem_third.mp member
    have seen := seed.axis_face side.2 (Wave.flag (from_long src.long) src.shell (Wave.front axis) back one)
    exact ((seed.place step).private_excludes seed.large key small seen one two
      (mem_third.mp (mem_erase.mp hit).2).2.2).elim
  omega

theorem arms : Arms src.ball x y marks (seed.pick step) := by
  intro side mem
  rw [pick,dif_pos mem]
  have good := seed.options step (number (activeSpokes src.ball x y marks) ⟨side,mem⟩)
  simpa only [label,Equiv.symm_apply_apply] using good

theorem start [NeZero n] : Start src.ball x y marks (seed.pick step) :=
  ⟨seed.inj,seed.faces,seed.arms step,(seed.arms step).layout src.long seed.inj seed.faces⟩

end Seed
variable [DecidableEq src.V] [NeZero n]

namespace Seed
variable (seed : Seed src prev x y marks) (step : Stage.Rise prev aux)

include seed in
theorem covered : ({x,y} : Set src.V) ⊆ prev.overlap src ∧
    ∀ point ∈ support (seedBatch marks).mid (seedBatch marks).w, point ∈ prev.overlap src := by
  constructor
  · rintro point (rfl|mem)
    · exact seed.seen.1
    exact (Set.mem_singleton_iff.mp mem).symm ▸ seed.seen.2
  rw [seed_support]
  intro point mem
  obtain ⟨idx,_,rfl⟩ := mem_image.mp mem
  exact seed.overlap.2.2 idx

def display : Display src step (seed.start step).pins where
  chart := seed.chart step
  place := seed.place step
  lands key slot := congrFun (seed.lands step key) slot

omit [DecidableEq src.V] in
theorem safe : (seed.chart step).Safe :=
  ShellRoute.SeedSpokes.safe_of_binary (seed.display step) (seed.start step).layout.binary (seed.start step).full

end Seed

end CFMPA.Quant.Star
