import Lean_Code.Foundations.Flow.FiveCode
import Lean_Code.Foundations.Geometry.Concentric

/-! The code margin X < 47/17 implies a strict angular margin and
    also a length bound. No integral comparison is needed here. -/
namespace CFMP7.Flow
open Ball Annulus Real Winding
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v t : Tet V}
  {p : V → V3} {R : Frames} {n : V → Spec.V4}

omit [DecidableEq V] in
theorem Five.bound (h : Five D (v 0) (v 1)) (hi : inner D (v 0) (v 1))
    (hp : Representative D p) : X p (v 0) (v 1) < 47/17 := by
  have pos (i : V) : 0 < normal (p i) 0 :=
    div_pos zero_lt_one (sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  obtain ⟨M,_,_,iso,h1,h2,h3,h4,h5,h6,h7⟩ :=
    ordered_axis (normal_unit (hp.1 _)) (normal_unit (hp.1 _))
      (axis_lower hp hi) (add_pos (pos _) (pos _))
  let m := fun i => M.mulVec (normal (p i))
  have unit (i : V) : Spec.lorentz (m i) (m i) = 1 :=
    (iso _ _).trans (normal_unit (hp.1 i))
  exact h.small hi hp (n := m) ⟨unit _,unit _,⟨h1,h2,h3,h4⟩,⟨h5,h6⟩,h7⟩ unit
    (fun _ _ => congrArg Neg.neg (iso _ _))

private theorem sinh_inc {x y : ℝ} (h : x ≤ y) : sinh x - x ≤ sinh y - y := by
  apply increase h (f := fun t => sinh t - t)
  intro t _
  have hs : HasDerivAt sinh (cosh t) t := by
    have hh := ((hasDerivAt_exp t).sub (hasDerivAt_id' t).neg.exp).div_const 2
    rw [show sinh = fun t => (exp t - exp (-t)) / 2 by ext t; rw [sinh_eq]]
    simpa only [Pi.neg_apply, Pi.sub_apply, cosh_eq, mul_neg_one, sub_neg_eq_add] using hh
  refine ⟨_,hs.sub (hasDerivAt_id' t),sub_nonneg.mpr ?_⟩
  nlinarith [cosh_pos t,cosh_sq t,sq_nonneg (sinh t)]

theorem hyperbolic_margin {H : ℝ} (h : cosh H < 47/17) :
    sinh (H/2) < 19/20 ∧ H < 19/10 := by
  have he := cosh_two_mul (H/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  have hu : sinh (H/2) < 19/20 := by
    nlinarith only [h,he,cosh_sq (H/2)]
  refine ⟨hu,?_⟩
  by_contra! hh
  linarith only [sinh_inc (show 0 ≤ H/2 by linarith),sinh_zero,hu,hh]

theorem five_angular {d H : ℝ} (hd : 0 ≤ d) (hu : d ≤ H) (h : cosh H < 47/17) :
    alpha d < π/4 - 1/40 := by
  have ht := (hyperbolic_margin h).1
  have hl : 0 ≤ sinh (d/2) := by
    linarith [sinh_inc (show 0 ≤ d/2 by linarith),sinh_zero]
  have hs : sinh (d/2) < 19/20 := by
    linarith [sinh_inc (show d/2 ≤ H/2 by linarith)]
  have he := increase (show sinh (d/2) ≤ 1 by linarith)
    (f := fun t => arctan t - t/2) (by
      intro t ht
      refine ⟨_,(hasDerivAt_arctan t).sub ((hasDerivAt_id' t).div_const 2),sub_nonneg.mpr ?_⟩
      rw [le_div_iff₀ (by positivity)]
      nlinarith [ht.1,ht.2])
  simp only [arctan_one] at he
  unfold alpha
  linarith

theorem Bridge.five_short (h : Bridge D v) (hi : Function.Injective v)
    (C : Chart D v n) (hh : cosh C.H < 47/17) :
    ∃ z, away v z ∧ face D (v 2) (v 3) z ∧ rim D (v 2) z ∧ rim D z (v 3) ∧
      |traceAngle n (arc v z)| < π-1/200 := by
  obtain ⟨z,hz,hf,hx,hy⟩ := h
  have ha : away v (v 2) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have hb : away v (v 3) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have hw (i : V) := five_angular (C.nonneg i) (width_le_H C i) hh
  refine ⟨z,hz,hf,hx,hy,?_⟩
  simp [arc,traceAngle]
  linarith only [abs_add_le (turn (n (v 2)) (n z)) (turn (n z) (n (v 3))),
    C.angular _ _ hx ha hz,C.angular _ _ hy hz hb,hw z,hw (v 2),hw (v 3)]

omit [DecidableEq V] in
theorem Five.length (h : Five D (v 0) (v 1)) (hp : Representative D p)
    (hi : inner D (v 0) (v 1)) (C : Chart D v n)
    (hx : cosh C.H = X p (v 0) (v 1)) :
    ∃ H, 0 ≤ H ∧ cosh H = X p (v 0) (v 1) ∧ H ≤ 532/135 ∧ H < 4 := by
  have hh := (hyperbolic_margin (hx.trans_lt (h.bound hi hp))).2
  exact ⟨C.H,C.pos.le,hx,by linarith,by linarith⟩

end
end CFMP7.Flow
