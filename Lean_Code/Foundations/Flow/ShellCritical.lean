import Lean_Code.Foundations.Flow.NestedControl
import Lean_Code.Foundations.Winding.CutControl

/-! No movies are required on shellable levels. Only a longest
    unresolved axis needs single-star routes. -/
namespace CFMP7.Winding.Cut
open Ball Annulus Real Flow Assembly Combinatorics
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {p : V → V3}

theorem control_shell_critical (q : Qualified D) (hs : Shellable D) (hp : Representative D p)
    (single : SingleCritical D p) (double : DoubleExceptions D) : Ball.Controlled D p := by
  refine ⟨hp,?_,fun _ _ => critical_length hp single⟩
  intro t ht
  obtain ⟨R,hc⟩ := frames_exist V D q p hp t ht
  refine ⟨positive_shell q hs hp double t ht,bound_of_angle hp ht ?_ ?_⟩
  · intro x y hi
    obtain ⟨l,h0,hx,_,h4⟩ := critical_length hp single hi
    rw [← hx]
    exact (Gram.cosh_upper h0 h4.le).le
  intro a hi
  obtain ⟨C,hx⟩ := diskCharts V D q p hp t ht R hc a hi
  by_cases h : Direct D (axes t a)
  · exact (Direct.bound ht hp hc a hi C hx h).1.le
  exact (ShortOrRun.bound ht hp hc a hi C hx (.inr (double t ht a hi h))).1.le

end
end CFMP7.Winding.Cut
