import Lean_Code.Foundations.Flow.ExceptionReduction

/-! No splitting is needed for the radial bound if there are three
    common rim neighbours. Subtract a multiple of their sum from the
    sum of the two axial normals so the time coordinate vanishes. -/
noncomputable section
namespace CFMP7.Flow
open Ball Annulus Real Winding Assembly

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v t : Tet V}
  {p : V → V3} {R : Frames} {n : V → Spec.V4} {x y : V}

def Three (D : Ball.Complex V) (x y : V) : Prop :=
  ∃ a : Fin 3 → V, Function.Injective a ∧ ∀ j, rim D x (a j) ∧ rim D (a j) y

private theorem time_cancel {u w : Spec.V4} (hw : 0 < w 0)
    (hu : Spec.lorentz u w = -6) (hh : Spec.lorentz w w ≤ -3) :
    -12 ≤ Spec.lorentz u u := by
  let c := u 0 / w 0
  let z := u - c • w
  have he : z 0 = 0 := by
    change u 0 - (u 0 / w 0) * w 0 = 0
    rw [div_mul_cancel₀ _ hw.ne',sub_self]
  have hz : 0 ≤ Spec.lorentz z z := by
    rw [Spec.lorentz,he]
    nlinarith only [sq_nonneg (z 1),sq_nonneg (z 2),sq_nonneg (z 3)]
  have heq : Spec.lorentz z z =
      Spec.lorentz u u - 2*c*Spec.lorentz u w + c^2*Spec.lorentz w w := by
    unfold z
    rw [Frame.sub_smul,Frame.symm u _,Frame.symm w _,Frame.sub_smul,Frame.sub_smul,
      Frame.symm w u]
    ring
  rw [heq,hu] at hz
  linarith only [hz,mul_le_mul_of_nonneg_left hh (sq_nonneg c),sq_nonneg (c-2)]

omit [DecidableEq V] in
theorem Three.bound (h : Three D x y) (hp : Representative D p) :
    X p x y ≤ 7 := by
  obtain ⟨a,inj,hr⟩ := h
  let N := fun i => normal (p i)
  let W := N (a 0) + N (a 1) + N (a 2)
  have pos (i : V) : 0 < N i 0 := div_pos zero_lt_one (sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  have hw : 0 < W 0 := add_pos (add_pos (pos _) (pos _)) (pos _)
  have hu (i : V) : Spec.lorentz (N i) (N i) = 1 := normal_unit (hp.1 i)
  have hrim (u v : V) (hr : rim D u v) : Spec.lorentz (N u) (N v) = -1 := by
    have hh := hp.2.1 u v hr.choose_spec.1.1
    rw [if_pos hr] at hh
    change -Spec.lorentz (N u) (N v) = 1 at hh
    linarith
  have hh (i j : Fin 3) (hne : i ≠ j) : Spec.lorentz (N (a i)) (N (a j)) ≤ -1 := by
    have he : 1 ≤ -Spec.lorentz (N (a i)) (N (a j)) := X_ge hp (inj.ne hne)
    linarith
  have addL (u v w : Spec.V4) :
      Spec.lorentz (u+v) w = Spec.lorentz u w + Spec.lorentz v w := by
    simp [Spec.lorentz]
    ring
  have addR (u v w : Spec.V4) :
      Spec.lorentz u (v+w) = Spec.lorentz u v + Spec.lorentz u w := by
    simp [Spec.lorentz]
    ring
  have ht : Spec.lorentz W W ≤ -3 := by
    simp only [W,addL,addR,hu]
    linarith only [hh 0 1 (by decide),hh 0 2 (by decide),hh 1 2 (by decide),
      hh 1 0 (by decide),hh 2 0 (by decide),hh 2 1 (by decide)]
  have hs : Spec.lorentz (N x+N y) W = -6 := by
    have hx (j) := hrim _ _ (hr j).1
    have hy (j) : Spec.lorentz (N y) (N (a j)) = -1 :=
      (Frame.symm _ _).trans (hrim _ _ (hr j).2)
    norm_num [W,addL,addR,hx,hy]
  have he := time_cancel hw hs ht
  simp only [addL,addR,hu,Frame.symm (N y) (N x)] at he
  change -Spec.lorentz (N x) (N y) ≤ 7
  linarith only [he]

omit [DecidableEq V] in
theorem Three.length (h : Three D (v 0) (v 1)) (hp : Representative D p) (C : Chart D v n)
    (hx : cosh C.H = X p (v 0) (v 1)) :
    ∃ H, 0 ≤ H ∧ cosh H = X p (v 0) (v 1) ∧ H ≤ 532/135 ∧ H < 4 := by
  have hc := hx.trans_le (h.bound hp)
  have ht := cosh_two_mul (C.H/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  have hh : C.H/2 ≤ sinh (C.H/2) := by
    have hv := increase (show 0 ≤ C.H/2 from half_pos C.pos |>.le)
      (f := fun t => sinh t - t) (by
        intro t _
        have hs : HasDerivAt sinh (cosh t) t := by
          have hd := ((hasDerivAt_exp t).sub (hasDerivAt_id' t).neg.exp).div_const 2
          rw [show sinh = fun t => (exp t - exp (-t)) / 2 by ext t; rw [sinh_eq]]
          simpa only [Pi.neg_apply, Pi.sub_apply, cosh_eq, mul_neg_one, sub_neg_eq_add] using hd
        exact ⟨_,hs.sub (hasDerivAt_id' t),sub_nonneg.mpr (Gram.cosh_ge_one t)⟩)
    simpa using hv
  have hu : C.H ≤ 7/2 := by nlinarith only [hh,ht,hc,cosh_sq (C.H/2)]
  exact ⟨C.H,C.pos.le,hx,by linarith,by linarith⟩

def SingleResidual (D : Ball.Complex V) : Prop :=
  ∀ x y, inner D x y → ¬ Three D x y → SingleRoutes D x y

theorem residual_control [Fintype V] (movie : Movies) (q : Qualified D)
    (hp : Representative D p) (single : SingleResidual D) (double : DoubleExceptions D) :
    Ball.Controlled D p := by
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
      angleAt p (axes t a) < π-1/200 ∧ Brief D (axes t a) (transformed p R a) := by
    obtain ⟨C,hx⟩ := diskCharts V D q p hp t ht R hc a hi
    by_cases h : Direct D (axes t a)
    · exact Direct.bound ht hp hc a hi C hx h
    exact ShortOrRun.bound ht hp hc a hi C hx (.inr (double t ht a hi h))
  refine ⟨positive_of_brief (movie V D q p hp t ht R hc) (fun i hi => (H (i,false) hi).2),
    bound_of_angle hp ht ?_ (fun a hi => (H a hi).1.le)⟩
  intro x y hi
  obtain ⟨l,h0,hx,_,h4⟩ := lengths x y hi
  rw [← hx]
  exact (Gram.cosh_upper h0 h4.le).le

end CFMP7.Flow

namespace CFMP7.Assembly.Lifts
open Flow Spec
open scoped Classical
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T} (m : Lifts P U E Γ)

theorem limit_of_residual [Countable E] (h7 : Seven P) (s : m.Exhaustion)
    (hs : m.Sectors s) (pack : Ball.Packing) (movie : Movies)
    (single : ∀ n i, SingleResidual (s.level n i).ball)
    (double : ∀ n i, DoubleExceptions (s.level n i).ball) : ∃ l, m.LimitData l := by
  refine m.limit_of_control h7 s ?_ hs
  intro n i
  letI := (s.level n i).finite
  obtain ⟨p,hp⟩ := pack _ _ (s.level n i).ok
  exact ⟨⟨p,hp⟩,residual_control movie (s.level n i).ok hp (single n i) (double n i)⟩

end CFMP7.Assembly.Lifts
