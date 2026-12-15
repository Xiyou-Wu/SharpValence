import Lean_Code.Proofs.Quant.ReserveCost
import Lean_Code.Proofs.Quant.Upper
import Lean_Code.Foundations.Geometry.Rays

/-! Read the widths of the two skipped disks back in the Gram matrix.
The reserve on the opposite edge controls the adjacent-edge mean. -/
noncomputable section
namespace CFMPA.Quant
open CFMP7 CFMP7.Ball CFMP7.Annulus CFMP7.Winding Real
open scoped Classical

theorem reserve_one {f b c R : ℝ} (hf : 1 < f) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (eq : Gram.face f b c = (f^2-1)*R^2) :
    (b+c)^2 + 2*(f-1) ≤ (b+c)^2 * exp (2*Annulus.B (Annulus.width |R| 1)) := by
  have hp : 0 < f^2-1 := by nlinarith
  have hz : 0 < f-1 := by linarith
  have hbc : 1 ≤ b*c := one_le_mul_of_one_le_of_one_le hb hc
  unfold Gram.face at eq
  have hp' : 1 < R^2 := by
    by_contra! h
    linarith only [eq,mul_le_of_le_one_right hp.le h,sq_nonneg b,sq_nonneg c,
      one_le_mul_of_one_le_of_one_le hf.le hbc]
  have hr : 1 < |R| := by nlinarith only [hp',sq_abs R,abs_nonneg R]
  have h1 : 0 < 1-(1/|R|)^2 := by
    rw [div_pow,one_pow,sq_abs]
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp')
  rw [width_B zero_le_one hr,exp_neg,exp_log h1,← div_eq_mul_inv,le_div_iff₀ h1]
  rw [div_pow,one_pow,sq_abs]
  have hh : 2*(f-1)*(R^2-1) ≤ (b+c)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < f+1 by linarith)
    linarith only [eq,mul_nonneg hz.le (sq_nonneg (b-c))]
  have hR : 0 < R^2 := by linarith
  rw [show 1-1/R^2 = (R^2-1)/R^2 by rw [sub_div,div_self hR.ne'], ← mul_div_assoc, div_le_iff₀ hR]
  linarith only [hh]

theorem reserve_pair {f u v x y : ℝ} (hf : 1 < f) (hu : 0 < u) (hv : 0 < v)
    (hx : u^2 + 2*(f-1) ≤ u^2 * exp (2*x))
    (hy : v^2 + 2*(f-1) ≤ v^2 * exp (2*y))
    (hxy : x+y ≤ 1.23) :
    f ≤ 1 + 4.9*((u+v)/4)^2 := by
  have h0 : 0 < f-1 := by linarith
  have he : exp (x+y) ≤ 3.45 := by
    rw [← le_log_iff_exp_le (by norm_num : (0:ℝ) < 3.45)]
    refine hxy.trans ((le_trans ?_ (log_bounds 3.45 (by norm_num) 5).1))
    norm_num [oddSum]
  have hh : u*v + 2*(f-1) ≤ u*v*exp (x+y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow, sq (exp _),← exp_add,
      show x+y+(x+y)=2*x+2*y by ring,exp_add]
    linarith only [mul_le_mul hx hy (by positivity) (by positivity),
      mul_nonneg h0.le (sq_nonneg (u-v))]
  linarith only [hh,mul_le_mul_of_nonneg_left he (mul_pos hu hv).le,sq_nonneg (u-v)]

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {p : V → V3}

theorem reserve_gram (hp : Representative D p) (v : Tet V) (inj : Function.Injective v)
    (h : inner D (v 0) (v 1)) (r : Star.Reserved D (v 0) (v 1) (v 2) (v 3)) :
    X p (v 0) (v 1) ≤ 1 + 4.9*((X p (v 2) (v 0) + X p (v 2) (v 1) +
      X p (v 3) (v 0) + X p (v 3) (v 1))/4)^2 := by
  have pos (i) : 0 < normal (p i) 0 :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  obtain ⟨M,_,hf,hi,a,b,c,d,ht,hw,he⟩ := ordered_axis (normal_unit (hp.1 _))
    (normal_unit (hp.1 _)) (axis_lower hp h) (add_pos (pos _) (pos _))
  obtain ⟨S⟩ := signed_of_frame hp v M hf hi a b c d ht hw he
  obtain ⟨C,_⟩ := S.chart hp
  let n := fun i => M.mulVec (normal (p i))
  have hu (i : V) : Spec.lorentz (n i) (n i) = 1 :=
    (hi _ _).trans (normal_unit (hp.1 _))
  have hl (i j : V) : -Spec.lorentz (n i) (n j) = X p i j := congrArg Neg.neg (hi _ _)
  have align : Aligned (n (v 0)) (n (v 1)) :=
    ⟨hu _,hu _,⟨a,b,c,d⟩,⟨ht,hw⟩,he⟩
  have h1 : 1 < X p (v 0) (v 1) := axis_lower hp h
  have hs (i : Fin 4) (h0 : i ≠ 0) (h1' : i ≠ 1) :
      0 < X p (v i) (v 0) + X p (v i) (v 1) ∧
      (X p (v i) (v 0) + X p (v i) (v 1))^2 + 2*(X p (v 0) (v 1)-1) ≤
        (X p (v i) (v 0) + X p (v i) (v 1))^2 * exp (2*Annulus.B (rayWidth n (v i))) := by
    have hh := align.face (hu (v i))
    rw [hl,hl,hl,X_eq p (v 0) (v i),X_eq p (v 1) (v i)] at hh
    have hr : ‖rayOf (n (v i))‖^2 = (n (v i)) 1^2 + (n (v i)) 2^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]; simp [rayOf,sq]
    rw [← hr] at hh
    have hb := X_ge hp (inj.ne h0)
    have hc := X_ge hp (inj.ne h1')
    exact ⟨by linarith only [hb,hc],by simpa only [abs_norm] using reserve_one h1 hb hc hh⟩
  obtain ⟨h2,r2⟩ := hs 2 (by decide) (by decide)
  obtain ⟨h3,r3⟩ := hs 3 (by decide) (by decide)
  rw [add_assoc (_ + _) _ _]
  exact reserve_pair h1 h2 h3 r2 r3 (reserved_total r inj C)

end CFMPA.Quant
