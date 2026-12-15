import Lean_Code.Foundations.Geometry.Bounds
import Lean_Code.Foundations.Shared.Ball

/-! R1 §5. From a representative in the affine chart to the exact Gram determinant. -/
noncomputable section
namespace CFMP7.Ball
open Spec Gram Real

variable {V : Type} {D : Complex V} {p : V → V3}

theorem normal_unit {x : V3} (h : 1 < dot x x) :
    lorentz (normal x) (normal x) = 1 := by
  have hc : dot x x = x 0*x 0 + (x 1*x 1 + x 2*x 2) := by
    simp [dot,Fin.sum_univ_succ]
  have hs : 0 < dot x x - 1 := by linarith
  simp [lorentz, normal, lift]
  field_simp
  rw [Real.sq_sqrt hs.le]
  linarith only [hc]

theorem lorentz_comm (u v : V4) : lorentz u v = lorentz v u := by unfold lorentz; ring

def J : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]

theorem det_J : J.det = -1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, J,
    Matrix.submatrix_apply, Fin.succAbove]

theorem entry_pair (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (M * J * M.transpose) i j = lorentz (M i) (M j) := by
  simp [lorentz, J, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem det_pair (u v w z : V4)
    (hu : lorentz u u = 1) (hv : lorentz v v = 1)
    (hw : lorentz w w = 1) (hz : lorentz z z = 1) :
    delta (-lorentz u v) (-lorentz u w) (-lorentz u z)
      (-lorentz v w) (-lorentz v z) (-lorentz w z) = det4 u v w z ^ 2 := by
  let M := Matrix.of ![u,v,w,z]
  have he : M * J * M.transpose =
      matrix (-lorentz u v) (-lorentz u w) (-lorentz u z)
        (-lorentz v w) (-lorentz v z) (-lorentz w z) := by
    ext i j
    rw [entry_pair]
    fin_cases i <;> fin_cases j <;> simp [show M 0 = u from rfl, show M 1 = v from rfl,
      show M 2 = w from rfl, show M 3 = z from rfl,matrix,hu,hv,hw,hz,lorentz_comm]
  have hh := congrArg Matrix.det he
  rw [matrix_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_J] at hh
  change _ = M.det ^ 2
  linarith only [hh]

theorem delta_eq_sq (h : Representative D p) (t : Tet V) :
    delta (X p (t 0) (t 1)) (X p (t 0) (t 2)) (X p (t 0) (t 3))
      (X p (t 1) (t 2)) (X p (t 1) (t 3)) (X p (t 2) (t 3)) = A p t ^ 2 :=
  det_pair _ _ _ _ (normal_unit (h.1 _)) (normal_unit (h.1 _))
    (normal_unit (h.1 _)) (normal_unit (h.1 _))

theorem X_ge (h : Representative D p) {x y : V} (hne : x ≠ y) : 1 ≤ X p x y := by
  have hh := h.2.1 x y hne
  split at hh
  · exact hh.ge
  · exact hh.le

theorem X_eq (p : V → V3) (x y : V) : X p x y = X p y x := by
  unfold X
  rw [lorentz_comm]

def angleAt (p : V → V3) (t : Tet V) :=
  angle (X p (t 0) (t 1)) (X p (t 0) (t 2)) (X p (t 0) (t 3))
    (X p (t 1) (t 2)) (X p (t 1) (t 3)) (X p (t 2) (t 3))

theorem determinant_bound (h : Representative D p) {t : Tet V} (ht : t ∈ D.blocks)
    (h23 : angleAt p ![t 2,t 3,t 0,t 1] ≤ π-1/200)
    (h13 : angleAt p ![t 1,t 3,t 0,t 2] ≤ π-1/200)
    (h12 : angleAt p ![t 1,t 2,t 0,t 3] ≤ π-1/200) :
    1/3000 < A p t ^ 2 := by
  have hg (i j : Fin 4) (ne : i ≠ j) := X_ge h ((D.simple t ht).ne ne)
  rw [← delta_eq_sq h]
  refine delta_lower (hg _ _ (by decide)) (hg _ _ (by decide)) (hg _ _ (by decide))
    (hg _ _ (by decide)) (hg _ _ (by decide)) (hg _ _ (by decide))
    ((delta_eq_sq h t).symm ▸ sq_nonneg _) ?_ ?_ ?_
  · simpa [angleAt,X_eq] using h23
  · simpa [angleAt,X_eq] using h13
  · simpa [angleAt,X_eq] using h12

end CFMP7.Ball

