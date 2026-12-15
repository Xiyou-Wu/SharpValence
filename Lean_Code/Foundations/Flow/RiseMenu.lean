import Lean_Code.Foundations.Flow.DoubleNext
import Lean_Code.Foundations.Combinatorics.FlowCollarStep

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux : Stage Q}
  {count : ℕ} {rows : Fin count → Row} {step : Stage.Rise prev aux}

def sectors : Row → ℕ
  | .two .. | .nearPrivate | .nearFrozen => 2
  | _ => 3

def reversed : Row → Bool
  | .nearPrivate | .nearFrozen => true
  | _ => false

def highSlot (flip : Bool) : Fin 4 := if flip then 3 else 2

def bid (first second : Row) (one two : Bool) :=
  ∃ side, Flow.D (ratio side) ≤ cost first (highSlot one) ∧
    Flow.D (ratio side)⁻¹ ≤ cost second (highSlot two)

structure Chart (step : Stage.Rise prev aux) (rows : Fin count → Row) where
  site : Fin count → I prev.ball
  turn : Fin count → Bool
  unique : Function.Injective site
  price : ∀ key, valence prev.ball (A (site key)) (Expansion.B (site key)) = sectors (rows key)

namespace Chart
variable (chart : Chart step rows) (key : Fin count)

def wall (flip : Bool) := step.side (chart.site key) (flip ^^ chart.turn key)

def landing (slot : Fin 4) : aux.V :=
  if slot < 2 then step.ownPoint (chart.site key) ((decide (slot = 1) ^^ reversed (rows key)) ^^ chart.turn key)
  else step.layer.r.d (chart.wall key (decide (slot = 3)))

theorem wall_inj : Function.Injective (chart.wall key) := by
  intro one two he
  have eq := step.side_injective _ he
  simpa using congrArg (fun flag => flag ^^ chart.turn key) eq

theorem high (flip : Bool) : chart.landing key (highSlot flip) = step.layer.r.d (chart.wall key flip) := by
  cases flip <;> rfl

theorem own {slot : Fin 4} (small : slot < 2) : chart.landing key slot ∈ step.layer.L (chart.site key) := by
  rw [landing,if_pos small]
  exact step.own_mem _ _

theorem large {slot : Fin 4} (big : ¬slot < 2) : slot = highSlot (decide (slot = 3)) := by
  fin_cases slot <;> first | rfl | contradiction

theorem data (slot : Fin 4) :
    chart.landing key slot ∉ Set.range step.inc ∧
    face aux.ball (step.inc (A (chart.site key))) (step.inc (Expansion.B (chart.site key)))
      (chart.landing key slot) ∧ ∀ vertex, vertex = A (chart.site key) ∨ vertex = Expansion.B (chart.site key) →
      rim aux.ball (step.inc vertex) (chart.landing key slot) ∧
      valence aux.ball (step.inc vertex) (chart.landing key slot) = if slot < 2 then 2 else 3 := by
  by_cases small : slot < 2
  · rw [if_pos small]
    exact step.spokes _ (chart.own key small)
  rw [if_neg small,landing,if_neg small]
  exact step.rays _ _

theorem priced_one {row : Row} (positive : 0 < fraction row 1) : sectors row = 2 := by
  cases row <;> first | rfl | simp [fraction,cost] at positive

theorem own_equal {other : Fin count} {slot pos : Fin 4} (small : slot < 2)
    (one : 0 < fraction (rows key) slot) (two : 0 < fraction (rows other) pos)
    (same : chart.landing key slot = chart.landing other pos) : key = other ∧ slot = pos := by
  have mem := chart.own key small
  have low : pos < 2 := by
    by_contra big
    rw [large big,chart.high] at same
    exact step.layer.apart _ _ mem _ same
  have eq := chart.unique (step.layer.separate _ _ _ mem (same.symm ▸ chart.own other low))
  subst other
  refine ⟨rfl,?_⟩
  by_contra ne
  have price : sectors (rows key) = 2 := by
    rcases (show slot = 1 ∨ pos = 1 by omega) with rfl|rfl
    · exact priced_one one
    exact priced_one two
  rw [landing,landing,if_pos small,if_pos low] at same
  have inj := step.own_injective (chart.site key) (by rw [chart.price,price]) same
  have diff : decide (slot = 1) ≠ decide (pos = 1) := by simp; omega
  apply diff
  simpa using congrArg (fun flag => (flag ^^ chart.turn key) ^^ reversed (rows key)) inj

theorem collision {first second : Fin count × Fin 4}
    (one : 0 < fraction (rows first.1) first.2) (two : 0 < fraction (rows second.1) second.2)
    (same : chart.landing first.1 first.2 = chart.landing second.1 second.2) (ne : first ≠ second) :
    first.1 ≠ second.1 ∧ ∃ left right, first.2 = highSlot left ∧ second.2 = highSlot right ∧
      chart.wall first.1 left = chart.wall second.1 right := by
  have notSmall : ¬first.2 < 2 := fun small => ne (Prod.ext (chart.own_equal _ small one two same).1
    (chart.own_equal _ small one two same).2)
  have notLow : ¬second.2 < 2 := fun small => ne.symm (Prod.ext (chart.own_equal _ small two one same.symm).1
    (chart.own_equal _ small two one same.symm).2)
  rw [large notSmall,large notLow,chart.high,chart.high] at same
  have eq := step.layer.r.injective same
  refine ⟨fun he => ne (Prod.ext he ?_),_,_,large notSmall,large notLow,eq⟩
  rw [he] at eq
  exact (large notSmall).trans ((congrArg highSlot (chart.wall_inj _ eq)).trans (large notLow).symm)

structure Safe : Prop where
  matchCost : ∀ key other left right, key ≠ other → chart.wall key left = chart.wall other right →
    0 < fraction (rows key) (highSlot left) → 0 < fraction (rows other) (highSlot right) →
    bid (rows key) (rows other) left right ∨ bid (rows other) (rows key) right left
  pair : ∀ key other thirdKey left right thirdSide, key ≠ other →
    chart.wall key left = chart.wall other right → chart.wall key left = chart.wall thirdKey thirdSide →
    thirdKey = key ∨ thirdKey = other

end Chart
end CFMP7.Flow.ShellRoute
