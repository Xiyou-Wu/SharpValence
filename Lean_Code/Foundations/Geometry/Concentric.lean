import Lean_Code.Foundations.Geometry.Center
import Lean_Code.Foundations.Geometry.Rim
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! R1 §2. Explicit proper, future Lorentz frames for all ordered
    interior axes of a block. -/
noncomputable section
namespace CFMP7.Ball
open Spec Frame Real

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

theorem det_pm (M : Mat4)
    (h : ∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y) :
    M.det = 1 ∨ M.det = -1 := by
  have he : M.transpose * J * M = J := by
    have H (i j : Fin 4) := h (Pi.single i 1) (Pi.single j 1)
    simp only [Matrix.mulVec_single_one] at H
    ext i j
    have hh := entry_pair M.transpose i j
    rw [Matrix.transpose_transpose] at hh
    rw [hh]
    change lorentz (M.col i) (M.col j) = _
    rw [H]
    fin_cases i <;> fin_cases j <;> simp [J,lorentz]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,det_J] at hd
  have heq : (M.det - 1) * (M.det + 1) = 0 := by linarith only [hd]
  rcases mul_eq_zero.mp heq with heq | heq
  · exact Or.inl (sub_eq_zero.mp heq)
  · exact Or.inr (by linarith only [heq])

def flipY : Mat4 := Matrix.diagonal ![1,-1,1,1]

theorem corrected {p q : V4} (F : V4 →ₗ[ℝ] V4)
    (h : ∀ x y, lorentz (F x) (F y) = lorentz x y)
    (hp : F p = pole) (hq : F q = south) :
    ∃ M : Mat4, M.det = 1 ∧
      (∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y) ∧
      M.mulVec p = pole ∧ M.mulVec q = south := by
  let M := LinearMap.toMatrix' F
  have hm (x : V4) : M.mulVec x = F x := LinearMap.toMatrix'_mulVec F x
  have hi (x y : V4) : lorentz (M.mulVec x) (M.mulVec y) = lorentz x y := by
    rw [hm,hm,h]
  rcases det_pm M hi with hd | hd
  · exact ⟨M,hd,hi,(hm _).trans hp,(hm _).trans hq⟩
  have hf (x y : V4) : lorentz (flipY.mulVec x) (flipY.mulVec y) = lorentz x y := by
    simp [lorentz,flipY,Matrix.mulVec_diagonal]
  refine ⟨flipY * M, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul,hd,flipY,Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]
  · intro x y
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hf,hi]
  · rw [← Matrix.mulVec_mulVec,hm,hp]
    funext j
    fin_cases j <;> simp [flipY,pole,Matrix.mulVec_diagonal]
  · rw [← Matrix.mulVec_mulVec,hm,hq]
    funext j
    fin_cases j <;> simp [flipY,south,Matrix.mulVec_diagonal]

theorem straighten {p q : V4} (hp : lorentz p p = -1) (hf : 0 < p 0)
    (hq : lorentz q q = 1) (ho : lorentz p q = 0) :
    ∃ M : Mat4, M.det = 1 ∧ 0 < M 0 0 ∧
      (∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y) ∧
      M.mulVec p = pole ∧ M.mulVec q = south := by
  have hc := boost_center hp hf
  have hz : boost p q 0 = 0 := by
    have he := boost_inner p p q
    rw [hc,ho] at he
    simpa [lorentz,pole] using he
  obtain ⟨h1,h2⟩ := align_south ((boost_inner p q q).trans hq) hz
  let T := (mirror (boost p q - south)).comp (boost p)
  have ht (x y : V4) : lorentz (T x) (T y) = lorentz x y :=
    (mirror_inner _ _ _).trans (boost_inner _ _ _)
  have htp : T p = pole := by rw [show T p = mirror _ (boost p p) from rfl,hc,h1]
  obtain ⟨M,hd,hi,hu,hv⟩ := corrected T ht htp (show T q = south from h2)
  refine ⟨M,hd,?_,hi,hu,hv⟩
  have h0 := hi p (Pi.single 0 1)
  rw [hu,Matrix.mulVec_single_one] at h0
  simp [lorentz,pole,Matrix.col] at h0
  linarith only [hf,h0]

theorem ordered_axis {u v : V4} (hu : lorentz u u = 1) (hv : lorentz v v = 1)
    (hs : 1 < -lorentz u v) (ht : 0 < u 0 + v 0) :
    ∃ M : Mat4, M.det = 1 ∧ 0 < M 0 0 ∧
      (∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y) ∧
      M.mulVec u 1 = 0 ∧ M.mulVec u 2 = 0 ∧ M.mulVec v 1 = 0 ∧ M.mulVec v 2 = 0 ∧
      0 < M.mulVec u 3 ∧ M.mulVec v 3 < 0 ∧ M.mulVec u 0 = M.mulVec v 0 := by
  have ha : lorentz (u+v) (u+v) < 0 := by
    unfold lorentz at hu hv hs ⊢
    simp only [Pi.add_apply]
    linarith only [hu,hv,hs]
  have hb : 0 < lorentz (v-u) (v-u) := by
    rw [lorentz_sub,hu,hv,Frame.symm v u]
    linarith only [hs]
  have hor : lorentz (u+v) (v-u) = 0 := by
    unfold lorentz at hu hv ⊢
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith only [hu,hv]
  let c := √(-lorentz (u+v) (u+v))
  let d := √(lorentz (v-u) (v-u))
  have hc : 0 < c := Real.sqrt_pos.mpr (neg_pos.mpr ha)
  have hd : 0 < d := Real.sqrt_pos.mpr hb
  let p := c⁻¹ • (u+v)
  let q := d⁻¹ • (v-u)
  have scl (a b : ℝ) (x y : V4) : lorentz (a • x) (b • y) = a*b*lorentz x y := by
    simp [lorentz]; ring
  have hp : lorentz p p = -1 := by
    unfold p
    rw [scl,← mul_inv,← pow_two,show c^2 = _ from Real.sq_sqrt (neg_pos.mpr ha).le]
    field_simp
    rw [div_self ha.ne]
  have hq : lorentz q q = 1 := by
    unfold q
    rw [scl,← mul_inv,← pow_two,show d^2 = _ from Real.sq_sqrt hb.le,inv_mul_cancel₀ hb.ne']
  have h0 : 0 < p 0 := mul_pos (inv_pos.mpr hc) ht
  have ho : lorentz p q = 0 := by unfold p q; rw [scl,hor,mul_zero]
  obtain ⟨M,hdet,hf,hiso,hp',hq'⟩ := straighten hp h0 hq ho
  have add : M.mulVec u + M.mulVec v = c • pole := by
    rw [← Matrix.mulVec_add,← hp',← Matrix.mulVec_smul,show c • p = u+v from smul_inv_smul₀ hc.ne' _]
  have sub : M.mulVec v - M.mulVec u = d • south := by
    rw [← Matrix.mulVec_sub,← hq',← Matrix.mulVec_smul,show d • q = v-u from smul_inv_smul₀ hd.ne' _]
  have a1 := congrFun add 1
  have a2 := congrFun add 2
  have a3 := congrFun add 3
  have b0 := congrFun sub 0
  have b1 := congrFun sub 1
  have b2 := congrFun sub 2
  have b3 := congrFun sub 3
  simp [pole,south] at a1 a2 a3 b0 b1 b2 b3
  exact ⟨M,hdet,hf,hiso,by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith⟩

theorem frames_exist : ∀ (V : Type) [Fintype V] (D : Complex V), Qualified D →
    ∀ p, Representative D p → ∀ t ∈ D.blocks, ∃ R, Concentric D t p R := by
  classical
  intro V _ D _ p hp t _
  have aux (a : Pair) : ∃ M : Mat4, Inside D t a.1 →
      let u := normal (p (axes t a 0))
      let v := normal (p (axes t a 1))
      M.det = 1 ∧ 0 < M 0 0 ∧
      (∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y) ∧
      M.mulVec u 1 = 0 ∧ M.mulVec u 2 = 0 ∧ M.mulVec v 1 = 0 ∧ M.mulVec v 2 = 0 ∧
      0 < M.mulVec u 3 ∧ M.mulVec v 3 < 0 ∧ M.mulVec u 0 = M.mulVec v 0 := by
    by_cases hi : Inside D t a.1
    · have h0 (x : V) : 0 < normal (p x) 0 :=
        div_pos zero_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr (hp.1 x)))
      obtain ⟨M,hM⟩ := ordered_axis (normal_unit (hp.1 (axes t a 0)))
        (normal_unit (hp.1 (axes t a 1))) (axis_lower hp (axes_lower a hi))
        (add_pos (h0 _) (h0 _))
      exact ⟨M,fun _ => hM⟩
    exact ⟨1, fun h => (hi h).elim⟩
  choose R hR using aux
  refine ⟨R, fun a hi => ?_⟩
  obtain ⟨hd,hf,hiso,h1,h2,h3,h4,h5⟩ := hR a hi
  refine ⟨hd,hf,hiso,?_,h5⟩
  intro i
  fin_cases i
  · exact ⟨h1,h2⟩
  · exact ⟨h3,h4⟩

end CFMP7.Ball


