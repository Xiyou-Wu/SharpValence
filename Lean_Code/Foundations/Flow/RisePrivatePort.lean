import Lean_Code.Foundations.Flow.RiseMenu
import Lean_Code.Foundations.Combinatorics.PortBoundaryTips

noncomputable section
namespace CFMP7.Flow.ShellRoute.Chart
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion Collar
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux : Stage Q}
  {count : ℕ} {rows : Fin count → Row} {step : Stage.Rise prev aux}
  (chart : Chart step rows) (key : Fin count)

theorem landing_mem_iff (other : Fin count) (slot : Fin 4) :
    chart.landing other slot ∈ step.layer.L (chart.site key) ↔ other = key ∧ slot < 2 := by
  constructor
  · intro mem
    have small : slot < 2 := by
      by_contra big
      rw [large big,chart.high] at mem
      exact step.layer.apart _ _ mem _ rfl
    exact ⟨chart.unique (step.layer.separate _ _ _ (chart.own other small) mem),small⟩
  rintro ⟨rfl,small⟩
  exact chart.own _ small

theorem adj_high_iff (point : aux.V) (flag : Bool) :
    PortAdj (step.layer.portChain (chart.site key)) point (chart.landing key (highSlot flag)) ↔
      point = step.ownPoint (chart.site key) (flag ^^ chart.turn key) := by
  rw [chart.high,wall]
  refine Iff.trans ⟨PortAdj.symm,PortAdj.symm⟩ ?_
  cases flag ^^ chart.turn key
  · rw [Stage.Rise.side,if_neg (by decide : ¬false = true),step.layer.port_g_iff,
      List.head?_eq_some_head (step.layer.positive _),Option.some.injEq]
    exact eq_comm
  rw [Stage.Rise.side,if_pos rfl,step.layer.port_f_iff,
    List.getLast?_eq_some_getLast (step.layer.positive _),Option.some.injEq]
  exact eq_comm

private theorem port_cases {point : aux.V} (mem : point ∈ step.layer.portChain (chart.site key)) :
    point ∈ step.layer.L (chart.site key) ∨ ∃ flag, point = chart.landing key (highSlot flag) := by
  have endpt (flip : Bool) : step.facePoint (chart.site key) flip =
      chart.landing key (highSlot (flip ^^ chart.turn key)) := by
    rw [chart.high,wall,Stage.Rise.facePoint]
    simp
  rcases step.layer.port_mem.mp mem with head|last|priv
  · exact .inr ⟨_,head.trans (endpt false)⟩
  · exact .inr ⟨_,last.trans (endpt true)⟩
  exact .inl priv

theorem private_pair {slot : Fin 4} (small : slot < 2) :
    let flag := decide (slot = 1) ^^ reversed (rows key)
    let wallTip := chart.landing key (highSlot flag)
    ∃ next, next ≠ wallTip ∧
      (next ∈ step.layer.L (chart.site key) ∨
        sectors (rows key) ≠ 2 ∧ next = chart.landing key (highSlot (!flag))) ∧
      ∀ point, PortAdj (step.layer.portChain (chart.site key)) (chart.landing key slot) point ↔
        point = next ∨ point = wallTip := by
  intro flag wallTip
  have landing : chart.landing key slot = step.ownPoint (chart.site key) (flag ^^ chart.turn key) :=
    if_pos small
  have edge := (chart.adj_high_iff key _ flag).mpr landing
  obtain ⟨first,last,diff,sides⟩ := step.layer.port_around (chart.own key small)
  obtain ⟨next,ne,pair⟩ : ∃ next, next ≠ wallTip ∧ ∀ point,
      PortAdj (step.layer.portChain (chart.site key)) (chart.landing key slot) point ↔
        point = next ∨ point = wallTip := by
    rcases (sides wallTip).mp edge with eq|eq
    · subst first
      exact ⟨last,diff.symm,fun point => (sides point).trans or_comm⟩
    subst last
    exact ⟨first,diff,sides⟩
  refine ⟨next,ne,?_,pair⟩
  have adj := (pair next).mpr (.inl rfl)
  rcases chart.port_cases key adj.right with mem|⟨other,eq⟩
  · exact .inl mem
  have different : other ≠ flag := fun he => ne (eq.trans (congrArg (fun side =>
    chart.landing key (highSlot side)) he))
  refine .inr ⟨?_,eq.trans (congrArg (fun side => chart.landing key (highSlot side)) ?_)⟩
  · intro two
    rw [eq,chart.adj_high_iff] at adj
    have same := step.own_injective (chart.site key) (by rw [chart.price,two]) (adj.symm.trans landing)
    apply different
    simpa using congrArg (fun side => side ^^ chart.turn key) same
  revert different
  cases other <;> cases flag <;> decide

end CFMP7.Flow.ShellRoute.Chart
