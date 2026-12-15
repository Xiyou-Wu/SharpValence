import Lean_Code.Foundations.Winding.Axial
import Lean_Code.Foundations.Geometry.AxisDisks

/-! R2 §4 and §7. Use the proper-time Lorentz frame of the concentric
circles. The complex coordinates in this frame differ by positive real
scales from the corresponding centers. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Winding Real
open CFMP7.Ball (Mat4 Aligned det4)
open scoped unitInterval

def BranchLift (u v x y : V4) (ω : ℝ) : Prop :=
  ∃ M : Mat4, M.det = 1 ∧
    (∀ a b, lorentz (M.mulVec a) (M.mulVec b) = lorentz a b) ∧
    Aligned (M.mulVec u) (M.mulVec v) ∧ 0 < M.mulVec u 0 ∧
    (ω : Angle) = ((rayOf (M.mulVec y)).arg : Angle) - ((rayOf (M.mulVec x)).arg : Angle)

variable {u v x y : V4} {ω : ℝ}

theorem branch_of_path {M : Mat4} (hd : M.det = 1)
    (hi : ∀ a b, lorentz (M.mulVec a) (M.mulVec b) = lorentz a b)
    (ha : Aligned (M.mulVec u) (M.mulVec v)) (ht : 0 < M.mulVec u 0)
    {γ : I → ℂ} (hc : Continuous γ) (hn : ∀ t, γ t ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h0 : γ 0 = (r : ℂ) * rayOf (M.mulVec x))
    (h1 : γ 1 = (s : ℂ) * rayOf (M.mulVec y)) : BranchLift u v x y (variation γ) := by
  refine ⟨M,hd,hi,ha,ht,?_⟩
  rw [variation_angle hc hn,h0,h1,Complex.arg_real_mul _ hr,Complex.arg_real_mul _ hs]

theorem axial_frame (hu : lorentz u u = 1) (hv : lorentz v v = 1)
    (ha : 1 < -lorentz u v) (ht : 0 < u 0 + v 0) :
    ∃ M : Mat4, M.det = 1 ∧
      (∀ a b, lorentz (M.mulVec a) (M.mulVec b) = lorentz a b) ∧
      Aligned (M.mulVec u) (M.mulVec v) ∧ 0 < M.mulVec u 0 := by
  obtain ⟨M,hd,hf,hi,a,b,c,d,hp,hq,he⟩ := Ball.ordered_axis hu hv ha ht
  have U := (hi u u).trans hu
  have V := (hi v v).trans hv
  refine ⟨M,hd,hi,⟨U,V,⟨a,b,c,d⟩,⟨hp,hq⟩,he⟩,?_⟩
  simp [lorentz,a,b,c,d,← he] at U V
  have hz : M.mulVec u 3 = -M.mulVec v 3 := by nlinarith only [U,V,hp,hq]
  have H := hi (u+v) (Pi.single 0 1)
  rw [Matrix.mulVec_add,Matrix.mulVec_single_one] at H
  simp [lorentz,Matrix.col,a,b,c,d,hz,← he] at H
  by_contra! h
  nlinarith only [H,ht,mul_nonpos_of_nonpos_of_nonneg h hf.le]

private theorem axial_ne (h : Aligned u v) (ha : 1 < -lorentz u v)
    (hx : lorentz x x = 1) (hb : 1 < -lorentz u x) (hd : 1 < -lorentz v x) : rayOf x ≠ 0 := by
  intro he
  have hx1 : x 1 = 0 := congrArg Complex.re he
  have hx2 : x 2 = 0 := congrArg Complex.im he
  have hh := Gram.face_pos ha.le hb.le hd.le
  rw [h.face hx,hx1,hx2] at hh
  norm_num at hh

private theorem signed_branch (h : Aligned u v) (ht : 0 < u 0) :
    Ball.turn x y = if 0 < det4 u v x y then -|Ball.turn x y| else |Ball.turn x y| := by
  obtain ⟨hu,hv,⟨a,b,c,d⟩,⟨hp,hq⟩,he⟩ := h
  simp [lorentz,a,b,c,d,← he] at hu hv
  have hz : v 3 = -u 3 := by nlinarith only [hu,hv,hp,hq]
  have U : u = ![u 0,0,0,u 3] := by funext i; fin_cases i <;> simp [a,b]
  have V : v = ![u 0,0,0,-u 3] := by funext i; fin_cases i <;> simp [c,d,he,hz]
  have hh : 0 < det4 u v x y ↔ x 1*y 2-x 2*y 1 < 0 := by
    rw [U,V,axis_det]
    exact ⟨fun h => neg_of_mul_pos_right h (by nlinarith only [mul_pos ht hp]),
      fun h => mul_pos_of_neg_of_neg (by nlinarith only [mul_pos ht hp]) h⟩
  rw [if_congr hh rfl rfl]
  unfold Ball.turn
  split_ifs <;> simp [abs_of_nonneg (arccos_nonneg _)]

/-- A real lifted turn strictly within a half-turn is determined by the
four normals, with the sign supplied by their ordered determinant. -/
theorem branch_formula (h : BranchLift u v x y ω) (hω : |ω| < π)
    (hx : lorentz x x = 1) (hy : lorentz y y = 1)
    (ha : 1 < -lorentz u v) (hb : 1 < -lorentz u x) (hc : 1 < -lorentz u y)
    (hd : 1 < -lorentz v x) (he : 1 < -lorentz v y) :
    |ω| = Gram.angle (-lorentz u v) (-lorentz u x) (-lorentz u y)
      (-lorentz v x) (-lorentz v y) (-lorentz x y) ∧
    ω = if 0 < det4 u v x y then -|ω| else |ω| := by
  obtain ⟨M,hM,hi,hal,ht,hang⟩ := h
  have Hx := (hi x x).trans hx
  have Hy := (hi y y).trans hy
  have ha' : 1 < -lorentz (M.mulVec u) (M.mulVec v) := by rw [hi]; exact ha
  have nx := axial_ne hal ha' Hx (by rw [hi]; exact hb) (by rw [hi]; exact hd)
  have ny := axial_ne hal ha' Hy (by rw [hi]; exact hc) (by rw [hi]; exact he)
  have ho : ω = Ball.turn (M.mulVec x) (M.mulVec y) := by
    rw [← Ball.turn_coe nx ny,turn_arg nx ny] at hang
    rw [turn_arg nx ny,← Complex.arg_coe_angle_toReal_eq_arg,← hang]
    exact (Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
      ⟨(abs_lt.mp hω).1,(abs_lt.mp hω).2.le⟩).symm
  rw [ho]
  constructor
  · simpa only [hi] using hal.turn_abs ha' Hx Hy
  · simpa only [det4_mulVec,hM,mul_one] using
      (signed_branch (x := M.mulVec x) (y := M.mulVec y) hal ht)

end CFMPA.Sharp
