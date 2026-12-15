import Lean_Code.Proofs.Sharp.Model

/-! Elementary identities in the parabolic projective plane. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set MeasureTheory

theorem D_self (z : H) : D z z = 1 := by
  have hp := z.property
  unfold D
  field_simp
  ring

theorem D_gt {z w : H} (h : z ≠ w) : 1 < D z w := by
  have hz := z.property
  have hw := w.property
  have H : 0 < (z.val.1-w.val.1)^2+(z.val.2-w.val.2)^2 := by
    rcases ne_or_eq z.val.1 w.val.1 with h1|h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) (sq_nonneg _)
    · have h2 : z.val.2 ≠ w.val.2 := fun e => h (Subtype.ext (Prod.ext h1 e))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h2))
  rw [D,lt_div_iff₀ (by positivity)]
  linarith

theorem bisect_eval (o q z : H) :
    bisect o q (liftK z) = 2*z.val.2*(D z o-D z q) := by
  have hz := z.property
  have ho := o.property
  have hq := q.property
  simp only [bisect,Form.eval,liftK,K,D]
  field_simp
  ring

theorem bisect_eq (o q z : H) :
    bisect o q (liftK z) = 0 ↔ D z o = D z q := by
  rw [bisect_eval,mul_eq_zero_iff_left (by have := z.property; positivity),sub_eq_zero]

theorem bisect_le (o q z : H) :
    bisect o q (liftK z) ≤ 0 ↔ D z o ≤ D z q := by
  rw [bisect_eval]
  have h : 0 < 2*z.val.2 := by have := z.property; positivity
  simpa only [mul_zero,sub_nonpos] using
    (mul_le_mul_iff_right₀ h (b := D z o-D z q) (c := 0))

theorem bisect_lt (o q z : H) :
    bisect o q (liftK z) < 0 ↔ D z o < D z q := by
  rw [bisect_eval]
  have h : 0 < 2*z.val.2 := by have := z.property; positivity
  simpa only [mul_zero,sub_neg] using
    (mul_lt_mul_iff_right₀ h (b := D z o-D z q) (c := 0))

theorem K_inj {x y : XY} (hx : 0 < x.2) (hy : 0 < y.2) (e : K x = K y) : x = y := by
  have he : x.1 = y.1 := by exact (congrArg Prod.fst e : (K x).1 = (K y).1)
  have hs : x.1^2+x.2^2 = y.1^2+y.2^2 := congrArg Prod.snd e
  rw [he] at hs
  exact Prod.ext he ((sq_eq_sq₀ hx.le hy.le).mp (add_left_cancel hs))

theorem liftK_inj : Function.Injective liftK :=
  fun x y h => Subtype.ext (K_inj x.property y.property h)

theorem liftK_mem (x : H) : liftK x ∈ parabolic := by
  change x.val.1^2 < x.val.1^2 + x.val.2^2
  exact lt_add_of_pos_right _ (sq_pos_of_pos x.property)

theorem liftK_surj {z : XY} (hz : z ∈ parabolic) : ∃ x : H, liftK x = z := by
  have h : 0 < z.2 - z.1^2 := sub_pos.mpr hz
  refine ⟨⟨(z.1,√(z.2-z.1^2)),sqrt_pos.mpr h⟩,?_⟩
  refine Prod.ext rfl ?_
  change z.1^2 + √(z.2-z.1^2)^2 = z.2
  rw [sq_sqrt h.le]
  ring

theorem K_continuous : Continuous K := by unfold K; fun_prop

theorem liftK_continuous : Continuous liftK := K_continuous.comp continuous_subtype_val

theorem parabolic_open : IsOpen parabolic := isOpen_lt (continuous_fst.pow 2) continuous_snd

end CFMPA.Dir
