import Lean_Code.Foundations.Combinatorics.FlowCollar
import Lean_Code.Foundations.Combinatorics.StepChain

noncomputable section
namespace CFMP7.Combinatorics.StepTower.Stage
open Ball Flags Component Expansion
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Pairing T} {prev aux : Stage Q}

structure Rise (prev aux : Stage Q) extends Link prev aux where
  layer : Collar (enlarge inc prev.ball) (F prev.ball) (I prev.ball)
  full : layer.Full
  done : layer.Done aux.ball
  left : ∀ idx, layer.a idx = inc (A idx)
  right : ∀ idx, layer.b idx = inc (Expansion.B idx)

theorem rise (prev : Stage Q) (large : ∀ axis, 7 ≤ target Q axis) :
    ∃ aux, Nonempty (Rise prev aux) := by
  obtain ⟨dst,inc,layer,keep,same,full,done,left,right⟩ := prev.advance_layer large
  refine ⟨dst,⟨⟨⟨inc,keep,done.sub,same,?_⟩,layer,full,done,left,right⟩⟩⟩
  exact fun first last hr => layer.no_old full done hr
    ((used_iff inc).mpr ⟨first,prev.used first,rfl⟩) ((used_iff inc).mpr ⟨last,prev.used last,rfl⟩)

namespace Rise
variable (step : Rise prev aux) (idx : I prev.ball)

theorem size : (step.layer.L idx).length = step.layer.degree idx -
    (valence prev.ball (A idx) (Expansion.B idx) + 3) := by
  let fan := step.layer.p idx
  have deg : valence (enlarge step.inc prev.ball) (step.layer.a idx) (step.layer.b idx) =
      step.layer.k idx + 1 := fan.c.degree fan.chain fan.allSeg
  rw [step.left,step.right,valence_enlarge] at deg
  rw [step.layer.count,deg,Nat.add_assoc]

theorem old {point : aux.V} : Used (enlarge step.inc prev.ball) point ↔ point ∈ Set.range step.inc := by
  rw [used_iff]
  exact ⟨fun ⟨vertex,_,he⟩ => ⟨vertex,he⟩,fun ⟨vertex,he⟩ => ⟨vertex,prev.used vertex,he⟩⟩

def side (flip : Bool) := if flip then step.layer.f idx else step.layer.g idx

theorem side_injective : Function.Injective (step.side idx) := by
  have ne := step.layer.r.distinct (step.layer.p idx) (step.layer.left idx) (step.layer.right idx)
  intro first second he
  cases first <;> cases second <;> simp [side,ne,Ne.symm ne] at *

theorem ends (flip : Bool) : step.inc (A idx) ∈ step.layer.r.base (step.side idx flip) ∧
    step.inc (Expansion.B idx) ∈ step.layer.r.base (step.side idx flip) := by
  rw [← step.left,← step.right]
  cases flip <;> simp [side,step.layer.left,step.layer.right]

def ownPoint (flip : Bool) : aux.V :=
  if flip then (step.layer.L idx).getLast (step.layer.positive idx)
  else (step.layer.L idx).head (step.layer.positive idx)

def facePoint (flip : Bool) : aux.V := step.layer.r.d (step.side idx flip)

theorem own_mem (flip : Bool) : step.ownPoint idx flip ∈ step.layer.L idx := by
  unfold ownPoint
  split
  · exact List.getLast_mem _
  exact List.head_mem _

private theorem bookends {V : Type} (points : List V) (pos : points ≠ []) (nd : points.Nodup)
    (enough : 2 ≤ points.length) : points.head pos ≠ points.getLast pos := by
  match points with
  | [] => simp at enough
  | [_] => simp at enough
  | first :: next :: tail =>
    rw [List.head_cons,List.getLast_cons_cons]
    have mem : (next :: tail).getLast (by simp) ∈ next :: tail := List.getLast_mem _
    exact fun he => (List.nodup_cons.mp nd).1 (he.symm ▸ mem)

theorem own_injective (short : valence prev.ball (A idx) (Expansion.B idx) ≤ 2) :
    Function.Injective (step.ownPoint idx) := by
  have enough : 2 ≤ (step.layer.L idx).length := by
    rw [step.size]
    have := step.layer.high idx
    omega
  have distinct : step.ownPoint idx false ≠ step.ownPoint idx true :=
    bookends _ (step.layer.positive idx) (step.layer.distinct idx) enough
  intro first second he
  cases first <;> cases second <;> simp [distinct,distinct.symm] at *

theorem spokes {point : aux.V} (privatePoint : point ∈ step.layer.L idx) :
    point ∉ Set.range step.inc ∧ face aux.ball (step.inc (A idx)) (step.inc (Expansion.B idx)) point ∧
    ∀ vertex, vertex = A idx ∨ vertex = Expansion.B idx →
      rim aux.ball (step.inc vertex) point ∧ valence aux.ball (step.inc vertex) point = 2 := by
  rw [← step.left,← step.right]
  refine ⟨fun old => step.layer.fresh idx _ privatePoint (step.old.mpr old),
    step.layer.private_face step.done privatePoint,fun vertex hv =>
      step.layer.private_price step.done privatePoint ?_⟩
  rw [step.left,step.right]
  exact hv.imp (congrArg step.inc) (congrArg step.inc)

theorem rays (flip : Bool) :
    step.facePoint idx flip ∉ Set.range step.inc ∧
    face aux.ball (step.inc (A idx)) (step.inc (Expansion.B idx)) (step.facePoint idx flip) ∧
    ∀ vertex, vertex = A idx ∨ vertex = Expansion.B idx →
      rim aux.ball (step.inc vertex) (step.facePoint idx flip) ∧
      valence aux.ball (step.inc vertex) (step.facePoint idx flip) = 3 := by
  refine ⟨fun old => step.layer.r.fresh _ (step.old.mpr old),?_,fun vertex hv =>
    step.layer.tip_price step.full step.done ?_⟩
  · rw [← step.left,← step.right]
    cases flip
    · exact step.layer.tip_face step.done (step.layer.right idx)
    exact step.layer.tip_face step.done (step.layer.left idx)
  rcases hv with rfl|rfl
  · exact (step.ends idx flip).1
  exact (step.ends idx flip).2

end Rise
end CFMP7.Combinatorics.StepTower.Stage
