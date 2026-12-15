import Lean_Code.Foundations.Winding.CutBrief

/-! R2. The cut count fixes orientation on every shellable layer,
while the same short-arc estimates yield the quantitative gap. -/
namespace CFMP7.Winding.Cut
open Ball Annulus Real Flow Assembly Combinatorics
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {p : V → V3}

theorem control_shell (q : Qualified D) (hs : Shellable D) (hp : Representative D p)
    (single : SingleResidual D) (double : DoubleExceptions D) : Ball.Controlled D p := by
  have lengths (x y : V) (hi : inner D x y) :
      ∃ H, 0 ≤ H ∧ cosh H = X p x y ∧ H ≤ 532/135 ∧ H < 4 := by
    let v : Tet V := ![x,y,x,y]
    obtain ⟨_,C,hx⟩ := single_chart hp v hi
    by_cases h : Three D x y
    · exact Three.length (v := v) h hp C hx
    exact upper_of_single (SingleRoutes.project (v := v) (single x y hi h) hi.1 C hx)
  refine ⟨hp,?_,lengths⟩
  intro t ht
  obtain ⟨R,hc⟩ := frames_exist V D q p hp t ht
  have H (a : Pair) (hi : Inside D t a.1) :
      angleAt p (axes t a) < π-1/200 := by
    obtain ⟨C,hx⟩ := diskCharts V D q p hp t ht R hc a hi
    by_cases h : Direct D (axes t a)
    · exact (Direct.bound ht hp hc a hi C hx h).1
    exact (ShortOrRun.bound ht hp hc a hi C hx (.inr (double t ht a hi h))).1
  refine ⟨positive_shell q hs hp double t ht,
    bound_of_angle hp ht ?_ (fun a hi => (H a hi).le)⟩
  intro x y hi
  obtain ⟨l,h0,hx,_,h4⟩ := lengths x y hi
  rw [← hx]
  exact (Gram.cosh_upper h0 h4.le).le

end
end CFMP7.Winding.Cut

