import Lean_Code.Foundations.Assembly.ActualClosed
import Lean_Code.Foundations.Flow.RiseComplete

noncomputable section
namespace CFMP7.Assembly.Actual
open Combinatorics Combinatorics.StepTower Flow Spec
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {P : Realization.Pairing T}

theorem control_of_double (src : Stage Q) (seven : Seven P) (rel : Relabel P (Glue.pairing Q))
    (both : DoubleExceptions src.ball) : Ball.Controlled src.ball (points src) :=
  control src (ShellRoute.single src seven rel (points src)) both

end CFMP7.Assembly.Actual
