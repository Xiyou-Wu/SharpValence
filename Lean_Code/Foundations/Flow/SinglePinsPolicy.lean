import Lean_Code.Foundations.Flow.SinglePinsPaths

noncomputable section
namespace CFMP7.Flow.SinglePins
open Ball DoubleStep Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {ball : Ball.Complex V} {src dst : V}
    {batch : Batch V} {plan : Schedule batch} {pins : Pins plan} {policy : Pins.Policy V}

def Via (ball : Ball.Complex V) (pins : Pins plan) (choices : pins.Choices ball) :=
  ∀ idx slot, face ball (pins.point ball idx).1 (pins.point ball idx).2 (choices idx slot)

def Off (ball : Ball.Complex V) (src dst : V) (pins : Pins plan) (choices : pins.Choices ball) :=
  ∀ idx slot, choices idx slot ≠ src ∧ choices idx slot ≠ dst ∧
    choices idx slot ∉ support plan.next.mid plan.next.w

def Joint (ball : Ball.Complex V) (pins : Pins plan) (choices : pins.Choices ball) :=
  ∀ tip first second, pins.Sends ball choices tip first → pins.Sends ball choices tip second →
    first ≠ second → (pins.Match ball first second ∨ pins.Match ball second first) ∧
      (∃ dir back, pins.keyEnd ball first.1 dir = pins.keyEnd ball second.1 back ∧
        pins.keyEnd ball first.1 (!dir) ≠ pins.keyEnd ball second.1 (!back)) ∧
      ∀ test, pins.Sends ball choices tip test → test = first ∨ test = second

def Extend (ball : Ball.Complex V) (src dst : V) (policy : Pins.Policy V) :=
  ∀ {batch : Batch V} {plan : Schedule batch} (pins : Pins plan), Physical ball src dst pins →
    (∀ path, 0 ≤ batch.w path) → (∑ path, batch.w path) = 1 → policy pins → 0 < pins.size ball →
    ∃ choices : pins.Choices ball, Via ball pins choices ∧ Off ball src dst pins choices ∧
      Joint ball pins choices ∧ ∀ turns, policy (pins.child ball turns choices)

theorem Physical.child (physical : Physical ball src dst pins)
    {choices : pins.Choices ball} (via : Via ball pins choices) (off : Off ball src dst pins choices)
    (joint : Joint ball pins choices) {turns : Pins.Turns batch}
    (aligned : Physical.AlignedNext ball src dst pins turns) :
    Physical ball src dst (pins.child ball turns choices) := by
  refine ⟨aligned,fun idx => (pins.specification ball idx).1,via,physical.nextLoaded turns,?_,?_,
    fun idx slot => (off idx slot).2.2,fun idx slot => ⟨(off idx slot).1,(off idx slot).2.1⟩⟩
  · intro tip first second hit also diff
    exact (joint tip first second (Pins.sends hit) (Pins.sends also) diff).2.1
  intro tip first second hit also diff
  obtain ⟨fit,_,only⟩ := joint tip first second (Pins.sends hit) (Pins.sends also) diff
  exact ⟨fit,fun test pay => only _ (Pins.sends pay)⟩

def Running (ball : Ball.Complex V) (src dst : V) (policy : Pins.Policy V)
    (batch : Batch V) (bills : List Flow.Edge) :=
  SingleFrozen ball src dst batch ∨ ∃ (plan : Schedule batch) (pins : Pins plan),
    Physical ball src dst pins ∧ plan.bills.Subperm bills ∧ (0 < pins.size ball → policy pins)

theorem Extend.advances (step : Extend ball src dst policy) :
    SingleAdvances ball src dst (Running ball src dst policy) := by
  intro batch bills nonneg mass running live
  obtain ⟨plan,pins,physical,available,current⟩ := running.resolve_left live
  let book := Pins.ledger physical.crossed physical.binary
  refine ⟨plan,book.pay.charge available,physical.reads,physical.fresh,?_⟩
  by_cases zero : pins.size ball = 0
  · exact .inl ((physical.frozen nonneg).mpr zero)
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨choices,via,off,joint,later⟩ := step pins physical nonneg mass (current pos) pos
  obtain ⟨turns,aligned⟩ := physical.arrange nonneg
  obtain ⟨index,inject,cover⟩ := pins.slots ball turns book nonneg physical.fresh
  exact .inr ⟨pins.after ball turns choices,pins.child ball turns choices,
    physical.child via off joint aligned,(pins.separate ball turns).bills choices inject cover,
    fun _ => later turns⟩

variable {marks : Fin 7 → V}

def Seed (ball : Ball.Complex V) (src dst : V) {marks : Fin 7 → V}
    {plan : Schedule (sevenBatch marks)} (pins : Pins plan) :=
  Function.Injective marks ∧ Physical ball src dst pins ∧ plan.bills.Subperm singleSeed

theorem Seed.routes {plan : Schedule (sevenBatch marks)} {pins : Pins plan}
    (seed : Seed ball src dst pins) (initial : 0 < pins.size ball → policy pins)
    (step : Extend ball src dst policy) : SingleRoutes ball src dst := by
  obtain ⟨inj,physical,available⟩ := seed
  have running : Running ball src dst policy (sevenBatch marks) singleSeed :=
    .inr ⟨plan,pins,physical,available,initial⟩
  obtain ⟨last,nonneg,mass,frozen,same,points,nodup,added,trace⟩ :=
    single_finish step.advances (fun _ => by change (0:ℝ) ≤ 1/7; norm_num) (seven_mass marks) running
  rw [seven_support] at same added
  have start (tip : V) (mem : tip ∈ univ.image marks) : through last.mid last.w tip = 1/7 := by
    obtain ⟨idx,hit,rfl⟩ := mem_image.mp mem
    exact (same _ (mem_image_of_mem _ hit)).trans (seven_load inj idx)
  refine ⟨last,_,points,nonneg,mass,by simp [card_image_of_injective _ inj],start,trace,nodup,?_,?_,frozen⟩
  · rw [added]
    exact disjoint_left.mpr fun _ mem later => (mem_sdiff.mp later).2 mem
  rw [added]
  apply union_sdiff_of_subset
  intro tip mem
  exact (through_pos _ _ nonneg _).mp (by rw [start tip mem]; norm_num)

theorem critical_of_seed {rep : V → V3}
    (init : ∀ src dst, Nested ball src dst → Longest ball rep src dst →
      ∃ (marks : Fin 7 → V) (plan : Schedule (sevenBatch marks)) (pins : Pins plan) (policy : Pins.Policy V),
        Seed ball src dst pins ∧ (0 < pins.size ball → policy pins) ∧ Extend ball src dst policy) :
    SingleCritical ball rep := by
  intro src dst nested longest
  obtain ⟨_,_,_,_,seed,initial,step⟩ := init src dst nested longest
  exact seed.routes initial step

end CFMP7.Flow.SinglePins
