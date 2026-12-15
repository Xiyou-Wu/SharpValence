import Lean_Code.Foundations.Flow.FiveControl
import Lean_Code.Foundations.Flow.ReducedStages
import Lean_Code.Foundations.Assembly.Disks

/-! Only the exceptional axes actually appearing on the chosen finite
    levels are queried. The chart and frame constructions are proved.
    The existence of the remaining routes and movies is still open. -/
noncomputable section
namespace CFMP7.Flow
open Ball Annulus Assembly

def SingleExceptions {V : Type} [DecidableEq V] (D : Ball.Complex V) : Prop :=
  ∀ x y, inner D x y → ¬ Five D x y → SingleRoutes D x y

def DoubleExceptions {V : Type} [DecidableEq V] (D : Ball.Complex V) : Prop :=
  ∀ t ∈ D.blocks, ∀ a : Pair, Inside D t a.1 → ¬ Direct D (axes t a) → Run D (axes t a)

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {p : V → V3}

theorem control_of_exceptions (movie : Movies) (q : Qualified D) (hp : Representative D p)
    (single : SingleExceptions D) (double : DoubleExceptions D) : Ball.Controlled D p := by
  refine control_with_exceptions hp ?_ single double ?_
  · intro v hi
    obtain ⟨_,C,hx⟩ := single_chart hp v hi
    exact ⟨_,C,hx⟩
  intro t ht
  obtain ⟨R,hR⟩ := frames_exist V D q p hp t ht
  exact ⟨R,hR,movie V D q p hp t ht R hR,diskCharts V D q p hp t ht R hR⟩

theorem control_of_five (movie : Movies) (q : Qualified D) (hp : Representative D p)
    (hf : ∀ x y, inner D x y → FiveFaces D x y) : Ball.Controlled D p := by
  classical
  refine five_controlled hp hf ?_ ?_
  · intro v hi
    obtain ⟨_,C,hx⟩ := single_chart hp v hi
    exact ⟨_,C,hx⟩
  intro t ht
  obtain ⟨R,hR⟩ := frames_exist V D q p hp t ht
  exact ⟨R,hR,movie V D q p hp t ht R hR,diskCharts V D q p hp t ht R hR⟩

theorem double_of_layers (layers : AvailableLayers) (q : Qualified D) :
    DoubleExceptions D := by
  intro t ht a hi _
  obtain ⟨_,_,_,_,hs,h0,hstep⟩ := layers V D q t ht a hi
  exact run_of_layers hs h0 hstep

end CFMP7.Flow

namespace CFMP7.Assembly.Lifts
open Flow Spec
open scoped Classical
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T} (m : Lifts P U E Γ)

theorem control_on_levels (s : m.Exhaustion) (pack : Ball.Packing) (movie : Movies)
    (single : ∀ n i, SingleExceptions (s.level n i).ball)
    (double : ∀ n i, DoubleExceptions (s.level n i).ball) : m.HasControl s := by
  intro n i
  letI := (s.level n i).finite
  obtain ⟨p,hp⟩ := pack _ _ (s.level n i).ok
  exact ⟨⟨p,hp⟩,control_of_exceptions movie (s.level n i).ok hp (single n i) (double n i)⟩

theorem limit_of_exceptions [Countable E] (h7 : Seven P) (s : m.Exhaustion)
    (hs : m.Sectors s) (pack : Ball.Packing) (movie : Movies)
    (single : ∀ n i, SingleExceptions (s.level n i).ball)
    (double : ∀ n i, DoubleExceptions (s.level n i).ball) : ∃ l, m.LimitData l :=
  m.limit_of_control h7 s (m.control_on_levels s pack movie single double) hs

end CFMP7.Assembly.Lifts
