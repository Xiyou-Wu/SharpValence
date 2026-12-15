import Lean_Code.Foundations.Flow.SevenCorners

/-! If all fourteen spokes of seven auxiliary vertices have Gram
    coefficients ≤ 7, no splitting is needed for the axial estimate. -/
namespace CFMP7.Flow.SevenCode
open Ball Annulus Real Finset Winding
noncomputable section

variable {V : Type} {D : Ball.Complex V} {p : V → V3} {x y : V}

private theorem cos_identity (u v : Spec.V4) (hu : rayOf u ≠ 0) (hv : rayOf v ≠ 0) :
    cos ((rayOf u).arg-(rayOf v).arg) * ‖rayOf u‖ * ‖rayOf v‖ = xy u v := by
  rw [cos_sub,Complex.cos_arg hu,Complex.cos_arg hv,Complex.sin_arg,Complex.sin_arg]
  have h1 := (norm_pos_iff.mpr hu).ne'
  have h2 := (norm_pos_iff.mpr hv).ne'
  field_simp
  simp [rayOf,xy]

private theorem ray_sq (u : Spec.V4) : ‖rayOf u‖^2 = u 1^2 + u 2^2 := by
  rw [Complex.norm_def,Real.sq_sqrt (Complex.normSq_nonneg _)]
  simp [Complex.normSq_apply,rayOf,sq]

theorem bound (hp : Representative D p) (a : Fin 7 → V) (inj : Function.Injective a)
    (hx : ∀ i, X p x (a i) ∈ Set.Icc (1:ℝ) 7)
    (hy : ∀ i, X p y (a i) ∈ Set.Icc (1:ℝ) 7) :
    X p x y < 51/2 := by
  by_contra! h
  let A := X p x y
  have ha : 1 < A := by unfold A; linarith
  have hd : 0 < A^2-1 := by nlinarith
  let r := √(A^2-1)
  have hr : r ^ 2 = A^2-1 := Real.sq_sqrt hd.le
  have hrp : 0 < r := Real.sqrt_pos.mpr hd
  have pos (i : V) : 0 < normal (p i) 0 :=
    div_pos zero_lt_one (sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  obtain ⟨M,_,_,iso,h1,h2,h3,h4,h5,h6,h7⟩ :=
    ordered_axis (normal_unit (hp.1 x)) (normal_unit (hp.1 y)) ha (add_pos (pos _) (pos _))
  let m := fun i => M.mulVec (normal (p i))
  have unit (i : V) : Spec.lorentz (m i) (m i) = 1 :=
    (iso _ _).trans (normal_unit (hp.1 i))
  have hl (i j : V) : -Spec.lorentz (m i) (m j) = X p i j :=
    congrArg Neg.neg (iso _ _)
  have al : Aligned (m x) (m y) :=
    ⟨unit _,unit _,⟨h1,h2,h3,h4⟩,⟨h5,h6⟩,h7⟩
  let z i := rayOf (m (a i))
  let s i := L A (X p x (a i)) (X p y (a i))
  have hi (i) : 0 < s i ∧ s i ≤ r*‖z i‖ := by
    obtain ⟨hs,he⟩ := lower h (hx i) (hy i)
    have hh := al.face (unit (a i))
    rw [hl,hl,hl,← ray_sq] at hh
    rw [hh] at he
    have hu : s i ^ 2 ≤ (r*‖z i‖)^2 := by
      rw [mul_pow,hr]
      exact he
    exact ⟨hs,le_of_sq_le_sq hu (by positivity)⟩
  have nz (i) : z i ≠ 0 := by
    intro he
    have hu := (hi i).1.trans_le (hi i).2
    simp [he] at hu
  obtain ⟨i,j,hij,H⟩ := close (fun i => (z i).arg)
  have he := al.project (m (a i)) (m (a j))
  simp only [hl] at he
  have hu := upper h (hx i) (hx j) (hy i) (hy j) (X_ge hp (inj.ne hij))
  have hh : Gram.num A (X p x (a i)) (X p x (a j)) (X p y (a i)) (X p y (a j))
      (X p (a i) (a j)) =
      cos ((z i).arg-(z j).arg)*(r*‖z i‖)*(r*‖z j‖) := by
    rw [show A = X p x y from rfl,he,← cos_identity _ _ (nz i) (nz j),← show r^2 = X p x y ^ 2 - 1 from hr]
    change _ = _ * (r*‖rayOf (m (a i))‖) * (r*‖rayOf (m (a j))‖)
    unfold z
    ring
  apply hu.not_gt
  rw [show X p x y = A from rfl,hh]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos H (hi i).2 (by norm_num) ((hi i).1.trans_le (hi i).2))
    (hi j).2 (by have := (hi i).1; positivity) ((hi j).1.trans_le (hi j).2)

theorem length {H : ℝ} (h : cosh H < 51/2) : H ≤ 532/135 := by
  have hq : (133/2160:ℝ) + 1 + (133/2160)^2/2 ≤ exp (133/2160) := by
    have hh := increase (show (0:ℝ) ≤ 133/2160 by norm_num)
      (f := fun t => exp t - t - t^2/2) (by
        intro t _
        refine ⟨_,((hasDerivAt_exp t).sub (hasDerivAt_id' t)).sub
          (((hasDerivAt_id' t).pow 2).div_const 2),?_⟩
        norm_num
        linarith [add_one_le_exp t])
    simp only [exp_zero] at hh
    linarith
  have hh : 51 < exp (532/135) := by
    rw [show (532/135:ℝ) = (64:ℕ)*(133/2160:ℝ) by norm_num,Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hq 64)
  rw [cosh_eq] at h
  exact (exp_lt_exp.mp (show exp H < exp (532/135) by linarith [exp_pos (-H)])).le

end
end CFMP7.Flow.SevenCode
