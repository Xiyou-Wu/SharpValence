import Lean_Code.Foundations.Flow.RiseSort
import Lean_Code.Foundations.Flow.RiseTip
import Lean_Code.Foundations.Flow.SeedSpokes
import Lean_Code.Foundations.Flow.RisePolicy

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower DoubleStep Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {P : Realization.Pairing T}

theorem sorts (src : Stage Q) (large : ∀ axis, 7 ≤ target Q axis) : Sorts src := by
  intro prev aux step batch plan pins view safe honest binary loaded key
  by_cases small : (source src pins key).2 < 2
  · exact view.private_sorted large safe honest binary loaded key small
  exact view.sorted_tip large safe honest key small

theorem inner_routes (src : Stage Q) (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    {left right : src.V} (inside : inner src.ball left right) : SingleRoutes src.ball left right := by
  have large := StepTower.high seven rel
  obtain ⟨marks,inj,faces⟩ := inner_seven src.ok inside
  obtain ⟨prev,_,seen,make⟩ := SeedSpokes.firstRound seven rel (src:=src) inside inj faces
  obtain ⟨aux,⟨step⟩⟩ := prev.rise large
  obtain ⟨pick,initial,view,safe,rows,_⟩ := make step
  apply initial.routes_of_pins (policy:=board src {left,right}) _ (single_extend large (sorts src large) left right)
  exact ⟨prev,aux,step,view,safe,seen,.inl (fun idx => by rw [rows idx]; trivial)⟩

theorem single (src : Stage Q) (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (rep : src.V → V3) : SingleCritical src.ball rep := by
  intro left right nested _
  exact inner_routes src seven rel nested.1.1

end CFMP7.Flow.ShellRoute
