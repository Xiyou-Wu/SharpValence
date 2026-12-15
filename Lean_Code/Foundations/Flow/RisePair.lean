import Lean_Code.Foundations.Flow.RiseRead

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion
open scoped Classical
attribute [local instance] Stage.finite Stage.live

theorem outer_enlarge_iff {V W : Type} (inc : V ↪ W) {ball : Ball.Complex V}
    {first second point : V} :
    outer (enlarge inc ball) (inc first) (inc second) (inc point) ↔ outer ball first second point := by
  refine ⟨?_,outer_embed inc⟩
  rintro ⟨⟨diff,one,two,_⟩,_,⟨mem,ends,tip⟩,uniq⟩
  obtain ⟨cell,hc,rfl⟩ := Finset.mem_image.mp mem
  have edge := (contains_embed inc cell first second).mp ends
  have extra := (mem_range_embed inc).mp tip
  refine ⟨⟨fun he => diff (congrArg inc he),fun he => one (congrArg inc he),
    fun he => two (congrArg inc he),cell,hc,edge,extra⟩,cell,⟨hc,edge,extra⟩,?_⟩
  rintro other ⟨ho,hit,more⟩
  have eq := uniq (inc ∘ other) ⟨in_enlarge inc ho,(contains_embed inc _ _ _).mpr hit,
    (mem_range_embed inc).mpr more⟩
  exact funext fun idx => inc.injective (congrFun eq idx)

private theorem swap_tips {V : Type} {ball : Ball.Complex V} {base first second : V}
    (tri : outer ball base first second) : outer ball base second first :=
  Roof.outer_reorder tri (by rw [Set.pair_comm first second]) tri.1.2.1 tri.1.1 tri.1.2.2.1.symm

variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux later src : Stage Q}
  {count : ℕ} {rows : Fin count → Row} {next : Stage.Rise aux later}
  {child : Chart next rows} {legs : Legs src count}

namespace Placed
variable (place : Placed child legs) {key other : Fin count} {left right : Bool}

theorem vertex_ne (key : Fin count) (dir : Bool) :
    place.vertex key dir ≠ place.vertex key (!dir) := by
  cases dir
  · exact (place.along key).swap.ne
  exact (place.along key).swap.ne.symm

theorem wall_triangle (key : Fin count) (side dir : Bool) :
    ∃ tip, outer aux.ball (place.vertex key dir) (place.vertex key (!dir)) tip ∧
      next.layer.r.base (child.wall key side) =
        {next.inc (place.vertex key dir),next.inc (place.vertex key (!dir)),next.inc tip} := by
  obtain ⟨point,tri,base⟩ := next.layer.r.other (next.inc.injective.ne (place.vertex_ne key dir))
    (place.wall_end key side dir) (place.wall_end key side (!dir))
  have mem : point ∈ next.layer.r.base (child.wall key side) := by rw [base]; simp
  obtain ⟨tip,rfl⟩ := next.old.mp (next.layer.r.used mem)
  exact ⟨tip,(outer_enlarge_iff next.inc).mp tri,base⟩

theorem side_of_outer (key : Fin count) (dir : Bool) {tip : aux.V}
    (tri : outer aux.ball (place.vertex key dir) (place.vertex key (!dir)) tip) :
    ∃! side, next.layer.r.base (child.wall key side) =
      {next.inc (place.vertex key dir),next.inc (place.vertex key (!dir)),next.inc tip} := by
  have ordered : (place.vertex key dir = A (child.site key) ∧
      place.vertex key (!dir) = Expansion.B (child.site key)) ∨
      (place.vertex key dir = Expansion.B (child.site key) ∧
      place.vertex key (!dir) = A (child.site key)) := by
    have := place.order key
    cases dir <;> simp only [Bool.not_true,Bool.not_false] <;> tauto
  have lifted := outer_embed next.inc tri
  have face : outer (enlarge next.inc aux.ball) (next.layer.a (child.site key))
      (next.layer.b (child.site key)) (next.inc tip) := by
    rw [next.left,next.right]
    rcases ordered with ⟨one,two⟩|⟨one,two⟩ <;> rw [one,two] at lifted
    · exact lifted
    exact Roof.outer_reorder lifted (Set.insert_comm ..) lifted.1.1.symm lifted.1.2.2.1 lifted.1.2.1
  obtain ⟨flag,base⟩ : ∃ flag, next.layer.r.base (next.side (child.site key) flag) =
      {next.layer.a (child.site key),next.layer.b (child.site key),next.inc tip} := by
    rcases (next.layer.p (child.site key)).ends face with he|he <;> rw [he]
    · exact ⟨true,next.layer.left _⟩
    exact ⟨false,next.layer.right _⟩
  have eq : next.layer.r.base (child.wall key (flag ^^ child.turn key)) =
      {next.inc (place.vertex key dir),next.inc (place.vertex key (!dir)),next.inc tip} := by
    have side : child.wall key (flag ^^ child.turn key) = next.side (child.site key) flag := by
      simp [Chart.wall]
    rw [side,base,next.left,next.right]
    rcases ordered with ⟨one,two⟩|⟨one,two⟩ <;> rw [one,two]
    exact Set.insert_comm ..
  exact ⟨_,eq,fun side hs => child.wall_inj key (next.layer.r.once _ _ (hs.trans eq.symm).subset)⟩

theorem wall_witness (ne : key ≠ other) (same : child.wall key left = child.wall other right) :
    ∃ dir back, place.vertex key dir = place.vertex other back ∧
      outer aux.ball (place.vertex key dir) (place.vertex key (!dir)) (place.vertex other (!back)) ∧
      next.layer.r.base (child.wall key left) = {next.inc (place.vertex key dir),
        next.inc (place.vertex key (!dir)),next.inc (place.vertex other (!back))} := by
  obtain ⟨dir,back,meet,diff⟩ := place.intersects ne same
  obtain ⟨tip,tri,base⟩ := place.wall_triangle key left dir
  have mem := place.wall_end other right (!back)
  rw [← same,base] at mem
  have off : place.vertex other (!back) ≠ place.vertex key dir := by
    rw [meet]; exact (place.vertex_ne other back).symm
  have third : place.vertex other (!back) = tip := by simpa [off,diff.symm] using mem
  subst tip
  exact ⟨dir,back,meet,tri,base⟩

include place in
theorem wall_unique {one two : Bool} (ne : key ≠ other)
    (same : child.wall key left = child.wall other right)
    (again : child.wall key one = child.wall other two) : left = one ∧ right = two := by
  obtain ⟨dir,back,_,_,base⟩ := place.wall_witness ne same
  have eq : child.wall key left = child.wall key one := by
    apply next.layer.r.once
    change next.layer.r.base (child.wall key left) ⊆ next.layer.r.base (child.wall key one)
    rw [base,Set.insert_subset_iff,Set.insert_subset_iff,Set.singleton_subset_iff]
    refine ⟨place.wall_end key one dir,place.wall_end key one (!dir),?_⟩
    rw [again]
    exact place.wall_end other two (!back)
  exact ⟨child.wall_inj key eq,child.wall_inj other (same.symm.trans (eq.trans again))⟩

theorem sides_of_outer {dir back : Bool} (meet : place.vertex key dir = place.vertex other back)
    (tri : outer aux.ball (place.vertex key dir) (place.vertex key (!dir)) (place.vertex other (!back))) :
    ∃! sides : Bool × Bool, child.wall key sides.1 = child.wall other sides.2 := by
  have ne : key ≠ other := by
    intro same
    subst other
    have eq : dir = back := by
      by_contra diff
      have : back = !dir := by cases dir <;> cases back <;> first | rfl | contradiction
      exact place.vertex_ne key dir (meet.trans (congrArg (place.vertex key) this))
    exact tri.1.2.2.1 (congrArg (fun flag => place.vertex key (!flag)) eq)
  obtain ⟨one,first,_⟩ := place.side_of_outer key dir tri
  have swapped := swap_tips tri
  rw [meet] at swapped
  obtain ⟨two,second,_⟩ := place.side_of_outer other back swapped
  have hit : child.wall key one = child.wall other two := by
    rw [meet,Set.pair_comm (next.inc (place.vertex key (!dir)))] at first
    exact next.layer.r.once _ _ (first.trans second.symm).subset
  refine ⟨(one,two),hit,fun sides same => ?_⟩
  exact Prod.ext (place.wall_unique ne same hit).1 (place.wall_unique ne same hit).2

theorem common_wall_iff (ne : key ≠ other) :
    (∃ left right, child.wall key left = child.wall other right) ↔
    ∃ dir back, place.vertex key dir = place.vertex other back ∧
      outer aux.ball (place.vertex key dir) (place.vertex key (!dir)) (place.vertex other (!back)) := by
  constructor
  · rintro ⟨left,right,same⟩
    obtain ⟨dir,back,meet,tri,_⟩ := place.wall_witness ne same
    exact ⟨dir,back,meet,tri⟩
  rintro ⟨dir,back,meet,tri⟩
  obtain ⟨sides,same,_⟩ := place.sides_of_outer meet tri
  exact ⟨sides.1,sides.2,same⟩

theorem wall_sides (meet : place.vertex key false = place.vertex other false)
    (tri : outer aux.ball (place.vertex key false) (place.vertex key true) (place.vertex other true)) :
    ∃ left right, child.wall key left = child.wall other right ∧
      ∀ one two, child.wall key one = child.wall other two → one = left ∧ two = right := by
  obtain ⟨sides,hit,uniq⟩ := place.sides_of_outer meet tri
  refine ⟨sides.1,sides.2,hit,fun one two same => ?_⟩
  have eq := uniq (one,two) same
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

variable {step : Stage.Rise prev aux}
  (active : ∀ key, place.vertex key false ∈ Set.range step.inc ∧
    place.vertex key true ∉ Set.range step.inc)
include active

theorem wall_collision (ne : key ≠ other) (same : child.wall key left = child.wall other right) :
    place.vertex key false = place.vertex other false ∧ place.vertex key true ≠ place.vertex other true ∧
    outer aux.ball (place.vertex key false) (place.vertex key true) (place.vertex other true) := by
  obtain ⟨dir,back,meet,tri,_⟩ := place.wall_witness ne same
  cases dir <;> cases back <;> simp only [Bool.not_true,Bool.not_false] at tri
  · exact ⟨meet,tri.1.2.2.1,tri⟩
  · exact ((active other).2 (meet ▸ (active key).1)).elim
  · exact ((active key).2 (meet.symm ▸ (active other).1)).elim
  obtain ⟨one,old⟩ := (active key).1
  obtain ⟨two,also⟩ := (active other).1
  exfalso
  apply step.closed one two
  rw [old,also]
  have turn := Roof.outer_reorder tri (Set.insert_comm ..) tri.1.1.symm tri.1.2.2.1 tri.1.2.1
  exact ⟨_,swap_tips turn⟩

theorem wall_iff_outer (ne : key ≠ other) :
    (∃ left right, child.wall key left = child.wall other right) ↔
    place.vertex key false = place.vertex other false ∧
    outer aux.ball (place.vertex key false) (place.vertex key true) (place.vertex other true) := by
  constructor
  · rintro ⟨left,right,same⟩
    obtain ⟨meet,_,tri⟩ := place.wall_collision active ne same
    exact ⟨meet,tri⟩
  rintro ⟨meet,tri⟩
  obtain ⟨one,two,hit,_⟩ := place.wall_sides meet tri
  exact ⟨one,two,hit⟩

theorem wall_opposite {point : aux.V} (ne : key ≠ other)
    (same : child.wall key left = child.wall other right)
    (base : next.layer.r.base (child.wall key left) =
      {next.inc (place.vertex key false),next.inc (place.vertex key true),next.inc point}) :
    point = place.vertex other true := by
  obtain ⟨_,diff,tri⟩ := place.wall_collision active ne same
  have mem := place.wall_end other right true
  rw [← same,base] at mem
  symm
  simpa [tri.1.2.1.symm,diff.symm] using mem

theorem wall_eq_iff {first second : aux.V} (ne : key ≠ other)
    (one : next.layer.r.base (child.wall key left) =
      {next.inc (place.vertex key false),next.inc (place.vertex key true),next.inc first})
    (two : next.layer.r.base (child.wall other right) =
      {next.inc (place.vertex other false),next.inc (place.vertex other true),next.inc second}) :
    child.wall key left = child.wall other right ↔
      place.vertex key false = place.vertex other false ∧
      first = place.vertex other true ∧ second = place.vertex key true := by
  constructor
  · intro same
    exact ⟨(place.wall_collision active ne same).1,place.wall_opposite active ne same one,
      place.wall_opposite active ne.symm same.symm two⟩
  rintro ⟨meet,rfl,rfl⟩
  rw [meet,Set.pair_comm (next.inc (place.vertex key true))] at one
  exact next.layer.r.once _ _ (one.trans two.symm).subset

theorem pair : ∀ key other thirdKey left right thirdSide, key ≠ other →
    child.wall key left = child.wall other right → child.wall key left = child.wall thirdKey thirdSide →
    thirdKey = key ∨ thirdKey = other := by
  intro key other thirdKey left right thirdSide ne same more
  by_cases eq : thirdKey = key
  · exact .inl eq
  right
  by_contra diff
  obtain ⟨_,_,base⟩ := place.wall_triangle key left false
  have one := place.wall_opposite active ne same base
  have two := place.wall_opposite active (Ne.symm eq) more base
  exact (place.wall_collision active diff (more.symm.trans same)).2.1 (two.symm.trans one)

end Placed
end CFMP7.Flow.ShellRoute
