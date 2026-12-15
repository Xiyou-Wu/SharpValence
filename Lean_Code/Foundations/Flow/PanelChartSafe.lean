import Lean_Code.Foundations.Flow.PanelChartWall

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep ShellRoute
open scoped Classical

def label (pool : Finset Slot) (key : Fin (Fintype.card ↥pool)) : Slot := ((number pool).symm key).val

theorem label_inj (pool : Finset Slot) : Function.Injective (label pool) :=
  Subtype.val_injective.comp (number pool).symm.injective

theorem label_mem (pool : Finset Slot) (key : Fin (Fintype.card ↥pool)) : label pool key ∈ pool :=
  ((number pool).symm key).property

theorem label_number (pool : Finset Slot) (slot : Slot) (mem : slot ∈ pool) :
    label pool (number pool ⟨slot,mem⟩) = slot := by simp [label]

theorem label_exists (pool : Finset Slot) (slot : Slot) : (∃ key, label pool key = slot) ↔ slot ∈ pool := by
  constructor
  · rintro ⟨key,rfl⟩
    exact label_mem _ _
  intro mem
  exact ⟨_,label_number pool slot mem⟩

def rows (pool : Finset Slot) (flags : Slot → Bool) (key : Fin (Fintype.card ↥pool)) :=
  (retag flags (label pool key)).1

theorem rate_cases (flags : Slot → Bool) (slot : Slot) :
    (∃ idx, slot = belt idx ∧ (retag flags slot).1 = .waist) ∨
    (∃ idx flag, slot = flank idx flag ∧ (retag flags slot).1 = near (flags slot)) ∨
    (retag flags slot).1 = .two .N .N := by
  have one : ∀ arm : Arm, arm.1 < 2 → ∃ idx, Sum.inl arm = flank idx false := by decide
  have two : ∀ arm : Arm, arm.1 < 2 → ∃ idx, Sum.inr (.inl arm) = flank idx true := by decide
  rcases slot with arm | (arm | idx)
  · by_cases small : arm.1 < 2
    · obtain ⟨idx,he⟩ := one arm small
      exact .inr (.inl ⟨idx,false,he,by simp [retag,ticket,row,small]⟩)
    exact .inr (.inr (by simp [retag,ticket,row,small]))
  · by_cases small : arm.1 < 2
    · obtain ⟨idx,he⟩ := two arm small
      exact .inr (.inl ⟨idx,true,he,by simp [retag,ticket,row,small]⟩)
    exact .inr (.inr (by simp [retag,ticket,row,small]))
  exact .inl ⟨idx,rfl,rfl⟩

theorem sector_count (flags : Slot → Bool) (slot : Slot) :
    degree slot = ShellRoute.sectors (retag flags slot).1 := by
  have near_eq (bit : Bool) : ShellRoute.sectors (near bit) = 2 := by cases bit <;> rfl
  rcases slot with arm | (arm | idx)
  · by_cases small : arm.1 < 2 <;> simp [degree,retag,ticket,row,small,near_eq] <;> rfl
  · by_cases small : arm.1 < 2 <;> simp [degree,retag,ticket,row,small,near_eq] <;> rfl
  rfl

theorem no_belt (flags : Slot → Bool) {slot : Slot} {choice : Bool}
    (positive : 0 < fraction (retag flags slot).1 (highSlot choice)) (idx : Fin 4) : slot ≠ belt idx := by
  rintro rfl
  change 0 < fraction .waist (highSlot choice) at positive
  cases choice <;> simp [fraction,highSlot,cost] at positive

attribute [local instance] Stage.finite Stage.live
namespace Start
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src aux later : Stage Q}
  {home : src.Cell} {which : Pair} {base : aux.Cell} {axis : Tet aux.V}
  {split : Split aux.V} {initial : Split src.V}
  (init : Start src home which aux base axis split initial) (step : Stage.Rise aux later)

theorem wall_cost (flags : Slot → Bool) {one two : Slot} {left right : Bool} (ne : one ≠ two)
    (hit : init.wall step one left = init.wall step two right)
    (first : 0 < fraction (retag flags one).1 (highSlot left))
    (second : 0 < fraction (retag flags two).1 (highSlot right)) :
    Flow.D (ratio .N) ≤ cost (retag flags one).1 (highSlot left) := by
  rcases rate_cases flags one with ⟨idx,eq,_⟩|⟨idx,flag,eq,price⟩|price
  · exact (no_belt flags first idx eq).elim
  · subst one
    cases left
    · exact (no_belt flags second idx ((init.flank_iff step ne.symm).mp hit).1).elim
    rw [price,show cost (near (flags (flank idx flag))) (highSlot true) = 6.068 by
      cases flags (flank idx flag) <;> rfl]
    norm_num [Flow.D,ratio]
  rw [price]
  cases left <;> exact le_rfl

def menu (pool : Finset Slot) (flags : Slot → Bool) : Chart step (rows pool flags) where
  site key := init.site (label pool key)
  turn key := init.turn step (label pool key)
  unique := init.site_inj.comp (label_inj pool)
  price key := (init.site_price (label pool key)).trans (sector_count flags _)

theorem menu_safe (pool : Finset Slot) (flags : Slot → Bool) : (init.menu step pool flags).Safe where
  matchCost key other left right ne hit first second := by
    have diff := (label_inj pool).ne ne
    have one := init.wall_cost step flags (left:=left) (right:=right) diff hit first second
    have two := init.wall_cost step flags (left:=right) (right:=left) diff.symm hit.symm second first
    refine .inl ⟨.N,one,?_⟩
    simpa only [ratio,inv_one] using two
  pair key other test left right flag ne hit also := by
    have eq := init.wall_pair step (one:=label pool key) (two:=label pool other) (test:=label pool test)
      (left:=left) (right:=right) (flag:=flag) ((label_inj pool).ne ne) hit also
    exact eq.imp (fun same => label_inj pool same) (fun same => label_inj pool same)

end Start
end CFMP7.Flow.SeedPanel
