import Lean_Code.Foundations.Flow.DoubleStep

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Side Row
open scoped Classical

def attach : Option Bool → Attach
  | some false => .left
  | some true => .right
  | none => .neither

def jointAt (tariff : Row) (slot : Fin 4) (left right : Option Bool) : Joint :=
  match tariff with
  | .two .. => .j2 (attach (if slot = 0 then left else right))
  | .nearPrivate => .j2 (attach (if slot = 0 then right else left))
  | .nearFrozen => if slot = 0 then .j2 (attach right) else .j2solo
  | .single => .j3single (attach right)
  | .merge | .waist => .j3 (attach left) (attach right)

theorem private_ok (input : Inlet) (positive : value input ≠ 0) (small : input.2 < 2)
    (left right : Option Bool) :
    privateCost (jointAt input.1.1 input.2 left right) ≤ factor input := by
  obtain ⟨⟨tariff,weight⟩,slot⟩ := input
  change slot < 2 at small
  fin_cases slot <;> first | contradiction | skip
  all_goals cases tariff <;> first | exact le_rfl | simp [value,fraction,cost] at positive

theorem shared_tip (input : Inlet) (high : 4.670 ≤ factor input) : ¬ input.2 < 2 := by
  obtain ⟨⟨tariff,weight⟩,slot⟩ := input
  change ¬ slot < 2
  fin_cases slot <;> first | decide | skip
  all_goals cases tariff <;> norm_num [factor,cost] at high

def freeTip (tariff : Row) (slot : Fin 4) (hint : Option Bool) : Option Bool :=
  match tariff with
  | .nearPrivate => if slot = 2 then some (hint.getD false) else none
  | .waist => hint
  | _ => none

theorem face_ok (input : Inlet) (positive : value input ≠ 0) (tip : ¬ input.2 < 2)
    (hint : Option Bool) :
    match freeTip input.1.1 input.2 hint with
    | none => 3.816 ≤ factor input
    | some _ => 3.738 ≤ factor input := by
  obtain ⟨⟨tariff,weight⟩,slot⟩ := input
  change ¬ slot < 2 at tip
  fin_cases slot <;> first | exact (tip (by decide)).elim | skip
  all_goals
    cases tariff with
    | two first second => first |
        exact (by norm_num : (3.816 : ℝ) ≤ 1 + 2 * 1.408).trans (alone_face first).1 |
        exact (by norm_num : (3.816 : ℝ) ≤ 1 + 2 * 1.408).trans (alone_face second).1
    | waist => simp [value,fraction,cost] at positive
    | _ => norm_num [freeTip,factor,cost,Flow.D,ratio] <;> split_ifs <;> try trivial

variable {V : Type} {batch : Batch V} {plan : Schedule batch}

structure Pins (plan : Schedule batch) where
  atEnd : Fin plan.n → Bool → V
  distinct : ∀ idx, atEnd idx false ≠ atEnd idx true
  hint : Fin plan.n → Fin 4 → Option Bool

namespace Pins
variable (pins : Pins plan)

def root (port : plan.Port) (rev : Bool) := pins.atEnd port.1 rev

theorem opposite (port : plan.Port) (rev : Bool) : pins.root port rev ≠ pins.root port (!rev) := by
  cases rev
  · exact pins.distinct _
  exact (pins.distinct _).symm

def Feeds (base tip : V) (port : plan.Port) := plan.hits tip port ∧ ∃ rev, pins.root port rev = base

def Crossed : Prop := ∀ tip first second, plan.hits tip first → plan.hits tip second → first ≠ second →
  ∃ rev back, pins.root first rev = pins.root second back ∧
    pins.root first (!rev) ≠ pins.root second (!back)

def Meets (port : plan.Port) (rev : Bool) :=
  ∃ other, other ≠ port ∧ pins.Feeds (pins.root port rev) (plan.lands port) other

def mode (port : plan.Port) : Option Bool :=
  if pins.Meets port false then some false else if pins.Meets port true then some true
  else freeTip (plan.row port.1) port.2 (pins.hint port.1 port.2)

def adjacent (idx : Fin plan.n) (slot : Fin 4) :=
  match plan.row idx with
  | .waist => pins.hint idx slot
  | _ => pins.mode (idx,slot)

def privateJoint (port : plan.Port) := jointAt (plan.row port.1) port.2
  (pins.adjacent port.1 2) (pins.adjacent port.1 3)

def quote (port : plan.Port) (rev : Bool) : Row :=
  if port.2 < 2 then
    if rev then secondRow (pins.privateJoint port) else firstRow (pins.privateJoint port)
  else if pins.mode port = some rev then .merge else .single

variable {pins} {tip : V} {port other : plan.Port} {rev back : Bool}

theorem free_mode (hit : plan.hits tip port) (only : ∀ test, plan.hits tip test → test = port) :
    pins.mode port = freeTip (plan.row port.1) port.2 (pins.hint port.1 port.2) := by
  have no (dir) : ¬ pins.Meets port dir := by
    rintro ⟨test,ne,ht,_⟩
    rw [hit.1] at ht
    exact ne (only _ ht)
  rw [mode,if_neg (no _),if_neg (no _)]

theorem shared_mode (hit : plan.hits tip port) (also : plan.hits tip other)
    (diff : port ≠ other) (only : ∀ test, plan.hits tip test → test = port ∨ test = other)
    (common : pins.root port rev = pins.root other back)
    (apart : pins.root port (!rev) ≠ pins.root other (!back)) : pins.mode port = some rev := by
  have yes : pins.Meets port rev := ⟨other,diff.symm,hit.1.symm ▸ also,back,common.symm⟩
  have no : ¬ pins.Meets port (!rev) := by
    rintro ⟨test,ne,ht,dir,eq⟩
    rw [hit.1] at ht
    obtain rfl := (only _ ht).resolve_left ne
    by_cases same : dir = back
    · rw [same,← common] at eq
      exact pins.opposite _ _ eq
    have : dir = !back := by cases dir <;> cases back <;> simp_all
    exact apart (this ▸ eq.symm)
  cases rev
  · exact if_pos yes
  change ¬ pins.Meets port false at no
  rw [mode,if_neg no,if_pos yes]

theorem singleton (pins : Pins plan) (hit : plan.hits tip port)
    (only : ∀ test, plan.hits tip test → test = port) :
    ∃ dir, Fan [plan.inlet port]
      [(pins.quote port dir,value (plan.inlet port)),(pins.quote port (!dir),value (plan.inlet port))]
      (value (plan.inlet port)) := by
  by_cases small : port.2 < 2
  · refine ⟨false,?_⟩
    simp only [quote,if_pos small,Bool.not_false,↓reduceIte,Bool.false_eq_true]
    exact Fan.priv _ (pins.privateJoint port) (private_ok _ hit.2 small _ _)
  have bound := face_ok (plan.inlet port) hit.2 small (pins.hint port.1 port.2)
  change (match freeTip (plan.row port.1) port.2 (pins.hint port.1 port.2) with
    | none => 3.816 ≤ factor (plan.inlet port) | some _ => 3.738 ≤ factor (plan.inlet port)) at bound
  rw [← free_mode (pins:=pins) hit only] at bound
  cases eq : pins.mode port with
  | none =>
    rw [eq] at bound
    exact ⟨false,by simpa [quote,small,eq] using Fan.solo _ bound⟩
  | some dir =>
    rw [eq] at bound
    refine ⟨dir,?_⟩
    cases dir <;> simpa [quote,small,eq] using Fan.mixed _ bound

theorem pair_quote (high : 4.670 ≤ factor (plan.inlet port)) (whereTo : pins.mode port = some rev) :
    pins.quote port rev = .merge ∧ pins.quote port (!rev) = .single := by
  have large : ¬ port.2 < 2 := shared_tip _ high
  cases rev <;> simp [quote,large,whereTo]

end Pins
end CFMP7.Flow.DoubleStep
