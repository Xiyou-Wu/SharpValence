import Lean_Code.Foundations.Flow.RiseMenu
import Lean_Code.Foundations.Combinatorics.FollowEdge

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src : Stage Q}
  {count : ℕ} {rows : Fin count → Row} {step : Stage.Rise prev aux}

abbrev Legs (src : Stage Q) (count : ℕ) := Fin count → Bool → src.V

structure Placed (chart : Chart step rows) (legs : Legs src count) where
  vertex : Legs prev count
  along : ∀ key, src.Follows prev (legs key false) (legs key true) (vertex key false) (vertex key true)
  inside : ∀ key, inner src.ball (legs key false) (legs key true)
  order : ∀ key, (vertex key false = A (chart.site key) ∧ vertex key true = Expansion.B (chart.site key)) ∨
    (vertex key false = Expansion.B (chart.site key) ∧ vertex key true = A (chart.site key))

namespace Chart
variable (src : Stage Q) (chart : Chart step rows)

def read (key : Fin count) (slot : Fin 4) : src.V := src.recenter aux (chart.landing key slot)

theorem same_key {first second : Fin count × Fin 4}
    (one : 0 < fraction (rows first.1) first.2) (two : 0 < fraction (rows second.1) second.2)
    (same : chart.landing first.1 first.2 = chart.landing second.1 second.2)
    (eq : first.1 = second.1) : first = second := by
  by_contra ne
  exact (chart.collision one two same ne).1 eq

theorem Safe.at_most {chart : Chart step rows} (ok : chart.Safe) {first second test : Fin count × Fin 4}
    (one : 0 < fraction (rows first.1) first.2) (two : 0 < fraction (rows second.1) second.2)
    (three : 0 < fraction (rows test.1) test.2)
    (same : chart.landing first.1 first.2 = chart.landing second.1 second.2)
    (more : chart.landing first.1 first.2 = chart.landing test.1 test.2)
    (ne : first ≠ second) : test = first ∨ test = second := by
  by_cases eq : first = test
  · exact .inl eq.symm
  obtain ⟨diff,left,right,fa,fb,hit⟩ := chart.collision one two same ne
  obtain ⟨_,other,thirdSide,ga,gb,also⟩ := chart.collision one three more eq
  have uniq : left = other := by
    have := fa.symm.trans ga
    cases left <;> cases other <;> first | rfl | contradiction
  subst other
  exact (ok.pair _ _ _ _ _ _ diff hit also).imp (chart.same_key three one more.symm)
    (chart.same_key three two (more.symm.trans same))

end Chart

namespace Placed
variable {chart : Chart step rows} {legs : Legs src count} (place : Placed chart legs)
  (large : ∀ axis, 7 ≤ target Q axis)

theorem vertex_mem (key : Fin count) (dir : Bool) : place.vertex key dir = A (chart.site key) ∨
    place.vertex key dir = Expansion.B (chart.site key) := by
  have := place.order key
  cases dir <;> tauto

theorem carried (key : Fin count) (dir : Bool) :
    src.liftVertex (legs key dir) = prev.liftVertex (place.vertex key dir) := by
  cases dir
  · exact (place.along key).lifts.1
  exact (place.along key).lifts.2

theorem wall_end (key : Fin count) (flip dir : Bool) :
    step.inc (place.vertex key dir) ∈ step.layer.r.base (chart.wall key flip) := by
  have pair := step.ends (chart.site key) (flip ^^ chart.turn key)
  rcases place.vertex_mem key dir with he|he <;> rw [he]
  · exact pair.1
  exact pair.2

theorem new_face (key : Fin count) (slot : Fin 4) :
    face aux.ball (step.inc (place.vertex key false)) (step.inc (place.vertex key true))
      (chart.landing key slot) := by
  have tri := (chart.data key slot).2.1
  rcases place.order key with ⟨one,two⟩|⟨one,two⟩ <;> rw [one,two]
  · exact tri
  obtain ⟨ne,ha,hb,cell,hc,⟨hf,hs⟩,ht⟩ := tri
  exact ⟨ne.symm,hb,ha,cell,hc,⟨hs,hf⟩,ht⟩

include place large in
theorem read_ok (key : Fin count) (slot : Fin 4) :
    chart.landing key slot ∈ src.overlap aux ∧ face src.ball (legs key false) (legs key true)
      (chart.read src key slot) ∧ chart.read src key slot ∉ prev.overlap src ∧
    ∀ dir, src.Follows aux (legs key dir) (chart.read src key slot)
      (step.inc (place.vertex key dir)) (chart.landing key slot) := by
  obtain ⟨seen,tri,one,two⟩ := (place.along key).split large step.toLink (place.inside key)
    (place.new_face key slot)
  refine ⟨seen,tri,src.recenter_fresh large step.toLink seen (chart.data key slot).1,?_⟩
  rintro (_|_)
  · exact one
  exact two.flip

include place large in
theorem read_eq {key other : Fin count} {slot pos : Fin 4} :
    chart.read src key slot = chart.read src other pos ↔ chart.landing key slot = chart.landing other pos :=
  src.recenter_eq_iff large (place.read_ok large key slot).1 (place.read_ok large other pos).1

private theorem common {V : Type} {first last left rightOne apex base tip : V}
    (ha : first ∈ ({apex,base,tip} : Set V)) (hb : last ∈ ({apex,base,tip} : Set V))
    (hc : left ∈ ({apex,base,tip} : Set V)) (hd : rightOne ∈ ({apex,base,tip} : Set V))
    (ne : first ≠ last) (diff : left ≠ rightOne) :
    first = left ∨ first = rightOne ∨ last = left ∨ last = rightOne := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
  grind

theorem intersects {key other : Fin count} {left right : Bool}
    (ne : key ≠ other) (same : chart.wall key left = chart.wall other right) :
    ∃ dir back, place.vertex key dir = place.vertex other back ∧
      place.vertex key (!dir) ≠ place.vertex other (!back) := by
  have one := place.wall_end key left false
  have two := place.wall_end key left true
  rw [same] at one two
  have overlap := common one two (place.wall_end other right false) (place.wall_end other right true)
    (step.inc.injective.ne (place.along key).swap.ne) (step.inc.injective.ne (place.along other).swap.ne)
  simp only [EmbeddingLike.apply_eq_iff_eq] at overlap
  have diff := chart.unique.ne ne
  have casesNe := fun he => diff (Expansion.once (chart.site key) (chart.site other) he)
  have order1 := place.order key
  have order2 := place.order other
  rcases overlap with eq|eq|eq|eq
  · exact ⟨false,false,eq,by simp only [Bool.not_false]; grind⟩
  · exact ⟨false,true,eq,by simp only [Bool.not_true,Bool.not_false]; grind⟩
  · exact ⟨true,false,eq,by simp only [Bool.not_true,Bool.not_false]; grind⟩
  exact ⟨true,true,eq,by simp only [Bool.not_true]; grind⟩

include place large in
theorem crosses {key other : Fin count} {left right : Bool}
    (ne : key ≠ other) (same : chart.wall key left = chart.wall other right) :
    ∃ dir back, legs key dir = legs other back ∧ legs key (!dir) ≠ legs other (!back) := by
  obtain ⟨dir,back,eq,diff⟩ := place.intersects ne same
  refine ⟨dir,back,src.liftVertex_injective large ?_,fun he => diff (prev.liftVertex_injective large ?_)⟩
  · rw [place.carried,place.carried,eq]
  rw [← place.carried,← place.carried,he]

end Placed
end CFMP7.Flow.ShellRoute
