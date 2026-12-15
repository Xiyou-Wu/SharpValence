import Lean_Code.Foundations.Geometry.Center
import Lean_Code.Foundations.Geometry.Packing

/-! A boost fixed by the sum of any separated pair gives a bounded
sheet of normals on every finite connected family of ordinary blocks. -/

noncomputable section
namespace CFMP7.Frame.Develop
open Realization Spec Real Ball
variable {V : Type} {D : Ball.Complex V} {p : V → V3}

def middle (u v : V4) := (√(-lorentz (u+v) (u+v)))⁻¹ • (u+v)

def shift (u v : V4) := boost (middle u v)

theorem shift_iso (u v x y : V4) :
    lorentz (shift u v x) (shift u v y) = lorentz x y := boost_inner _ _ _

theorem shift_inj (u v : V4) : Function.Injective (shift u v) :=
  (boost_bijective _).1

private theorem pole_sum {u v : V4} (hu : lorentz u u = 1) (hv : lorentz v v = 1)
    (ht : 0 < u 0 + v 0) (h : lorentz u v < -1) :
    ∃ c : ℝ, 0 < c ∧ c^2 = -(2 + 2 * lorentz u v) ∧
      shift u v u + shift u v v = c • pole := by
  let c := √(-lorentz (u+v) (u+v))
  have hg : lorentz (u+v) (u+v) = 2 + 2 * lorentz u v := by
    unfold lorentz at *
    simp only [Pi.add_apply]
    linarith
  have hn : 0 < -lorentz (u+v) (u+v) := by linarith
  have hc : 0 < c := Real.sqrt_pos.mpr hn
  have he : c^2 = -lorentz (u+v) (u+v) := Real.sq_sqrt hn.le
  have hm : middle u v = c⁻¹ • (u+v) := rfl
  have hu' : lorentz (middle u v) (middle u v) = -1 := by
    rw [hm,show lorentz (c⁻¹ • (u + v)) (c⁻¹ • (u + v)) =
      (c^2)⁻¹ * lorentz (u+v) (u+v) from by
        simp only [lorentz,Pi.smul_apply,smul_eq_mul,← inv_pow]; ring]
    rw [he,inv_neg,neg_mul,inv_mul_cancel₀ (neg_pos.mp hn).ne]
  have hp : 0 < middle u v 0 := mul_pos (inv_pos.mpr hc) ht
  have hh : shift u v (middle u v) = pole := boost_center hu' hp
  refine ⟨c,hc,he.trans (congrArg Neg.neg hg),?_⟩
  rw [← hh,hm,map_smul,smul_inv_smul₀ hc.ne',map_add]

theorem shift_bounds (hp : Representative D p) {a b : V} (hab : 1 < X p a b)
    {B : ℝ} (hub : X p a b ≤ B) :
    let u := normal (p a)
    let v := normal (p b)
    (∀ i, 0 ≤ shift u v (normal (p i)) 0) ∧
      shift u v u 0 ≤ 2*B ∧ shift u v v 0 ≤ 2*B := by
  intro u v
  have ht (i) : 0 < normal (p i) 0 :=
    div_pos one_pos (sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  change 1 < -lorentz u v at hab
  change -lorentz u v ≤ B at hub
  obtain ⟨c,hc,he,h⟩ := pole_sum (normal_unit (hp.1 a)) (normal_unit (hp.1 b))
    (add_pos (ht a) (ht b)) (by change lorentz u v < -1; linarith)
  have hcB : c ≤ 2*B := by
    change c^2 = -(2+2*lorentz u v) at he
    nlinarith
  have ha : a ≠ b := by
    intro eq
    have H : u = v := congrArg (fun i => normal (p i)) eq
    rw [H,show lorentz v v = 1 from normal_unit (hp.1 _)] at hab
    norm_num at hab
  have pos (i) : 0 ≤ shift u v (normal (p i)) 0 := by
    let w := normal (p i)
    have h1 : lorentz u w + lorentz v w ≤ 0 := by
      by_cases h : a = i
      · subst i
        have hh : 1 ≤ -lorentz v w := X_ge hp ha.symm
        have e : lorentz u w = 1 := normal_unit (hp.1 _)
        linarith
      have hh : 1 ≤ -lorentz u w := X_ge hp h
      by_cases h : b = i
      · subst i
        have e : lorentz v w = 1 := normal_unit (hp.1 _)
        linarith
      have hk : 1 ≤ -lorentz v w := X_ge hp h
      linarith
    have eq : lorentz (shift u v u + shift u v v) (shift u v w) = lorentz u w + lorentz v w := by
      rw [← shift_iso u v u w,← shift_iso u v v w]
      simp only [lorentz,Pi.add_apply]
      ring
    rw [show shift u v u + shift u v v = _ from h] at eq
    have hh := eq.trans_le h1
    simp [lorentz,pole] at hh
    exact nonneg_of_mul_nonneg_right hh hc
  have H : shift u v u 0 + shift u v v 0 = c := by
    change (shift u v u + shift u v v) 0 = c
    rw [show shift u v u + shift u v v = _ from h]
    simp [pole]
  have hu : 0 ≤ shift u v u 0 := pos a
  have hv : 0 ≤ shift u v v 0 := pos b
  exact ⟨pos,by linarith,by linarith⟩

theorem adjacent_bound {u v w : V4} {ε B H : ℝ} (hε : 0 < ε) (hB : 0 < B) (hH : 0 < H)
    (hu : lorentz u u = 1) (hv : lorentz v v = 1) (hw : lorentz w w = 1)
    (h : lorentz u v ≤ -1-ε) (h1 : 0 ≤ u 0) (h2 : 0 ≤ v 0) (h3 : 0 ≤ w 0)
    (hub : u 0 ≤ B) (hvb : v 0 ≤ B)
    (huw : -lorentz u w ≤ H) (hvw : -lorentz v w ≤ H) :
    w 0 ≤ 1 + (8 * B * H + (2*B)^2) / ε := by
  let a := u+v
  have ha : lorentz a a ≤ -ε := by
    unfold a
    unfold lorentz at *
    simp only [Pi.add_apply]
    linarith
  have hb : -lorentz a w ≤ 2*H := by
    unfold a
    unfold lorentz at *
    simp only [Pi.add_apply]
    linarith
  have h4 : 0 ≤ a 0 := add_nonneg h1 h2
  have h5 : a 0 ≤ 2*B := by change u 0 + v 0 ≤ 2*B; linarith
  have hq : 0 ≤ 2 * a 0 * w 0 * (-lorentz a w) +
      (w 0)^2 * lorentz a a + (a 0)^2 := by
    have eq : 2 * a 0 * w 0 * (-lorentz a w) + (w 0)^2 * lorentz a a + (a 0)^2 =
        (a 0 * w 1 - w 0 * a 1)^2 + (a 0 * w 2 - w 0 * a 2)^2 +
        (a 0 * w 3 - w 0 * a 3)^2 := by
      unfold lorentz at hw ⊢
      linear_combination -(a 0)^2 * hw
    rw [eq]
    positivity
  have he : ε * (w 0)^2 ≤ 8*B*H*w 0 + (2*B)^2 := by
    linarith only [hq,mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*a 0*w 0 by positivity),
      mul_le_mul_of_nonneg_left ha (sq_nonneg (w 0)),
      mul_le_mul_of_nonneg_right h5 (show 0 ≤ H*w 0 by positivity),pow_le_pow_left₀ h4 h5 2]
  rcases le_or_gt (w 0) 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (by norm_num)
  rw [le_div_iff₀ hε]
  apply le_of_mul_le_mul_right _ (show 0 < w 0 by linarith)
  linarith only [he,mul_le_mul_of_nonneg_left h.le (sq_nonneg (2*B))]

theorem boxed {u : V4} {B : ℝ} (hu : lorentz u u = 1) (ht : 0 ≤ u 0) (hb : u 0 ≤ B) :
    u ∈ Set.Icc (fun _ => -(B+1)) (fun _ => B+1) := by
  have he : (u 0)^2 ≤ B^2 := pow_le_pow_left₀ ht hb 2
  unfold lorentz at hu
  constructor <;> intro i <;> fin_cases i <;> norm_num <;>
    nlinarith! only [he,hu,ht,hb,ht.trans hb,sq_nonneg (u 1),sq_nonneg (u 2),sq_nonneg (u 3)]

end CFMP7.Frame.Develop
