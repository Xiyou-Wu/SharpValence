import Lean_Code.Proofs.Hessian.Positive

/-! Inverting the actual length Gram matrix at an ordinary vector.
Coordinates are in the CFMP7.Slot order 01, 02, 03, 12, 13, 23. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def lengthGram (x : Six) := Gram.matrix (cosh (x 0)) (cosh (x 1)) (cosh (x 2))
  (cosh (x 3)) (cosh (x 4)) (cosh (x 5))

def dualGram (x : Six) := (lengthGram x)⁻¹
def dualD (x v : Six) : M4 := Matrix.of fun i j => fderiv ℝ (fun z => dualGram z i j) x v
def oppSlot (i j : Fin 4) := (5 : Fin 6) - Glue.index i j
def discr (x : Six) := Local.disc (cosh ∘ x)

theorem gram_det (x : Six) : (lengthGram x).det = -discr x := Gram.matrix_det _ _ _ _ _ _
theorem discr_pos (x : Six) (hx : x ∈ domain) : 0 < discr x :=
  (Local.angle_iff_disc hx.1 0).mp (hx.2 0)
theorem gram_unit (x : Six) (hx : x ∈ domain) : IsUnit (lengthGram x).det := by
  rw [gram_det,isUnit_iff_ne_zero]
  exact neg_ne_zero.mpr (discr_pos x hx).ne'

theorem gram_diag (x : Six) (i : Fin 4) : lengthGram x i i = 1 := by fin_cases i <;> rfl
theorem gram_entry (x : Six) (i j : Fin 4) (hne : i ≠ j) :
    lengthGram x i j = -cosh (x (Glue.index i j)) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hne rfl)

theorem dual_cofactor (x : Six) (i j : Fin 4) :
    dualGram x i j = -(lengthGram x).adjugate i j / discr x := by
  rw [dualGram,Matrix.inv_def,gram_det,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]
  ring

private def minor3 (a b c d e f g h i : ℝ) :=
  a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

private def faceAt (x : Six) : Fin 4 → ℝ := ![
  Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5)),
  Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)),
  Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4)),
  Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3))]

set_option maxHeartbeats 1500000 in
private theorem adj_diag (x : Six) (i : Fin 4) :
    (lengthGram x).adjugate i i = -faceAt x i := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three]
  fin_cases i
  · change (-1)^(0+0 : ℕ) * minor3 1 (-(cosh (x 3))) (-(cosh (x 4))) (-(cosh (x 3))) 1 (-(cosh (x 5))) (-(cosh (x 4))) (-(cosh (x 5))) 1 = -Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5))
    unfold minor3 Gram.face
    ring
  · change (-1)^(1+1 : ℕ) * minor3 1 (-(cosh (x 1))) (-(cosh (x 2))) (-(cosh (x 1))) 1 (-(cosh (x 5))) (-(cosh (x 2))) (-(cosh (x 5))) 1 = -Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5))
    unfold minor3 Gram.face
    ring
  · change (-1)^(2+2 : ℕ) * minor3 1 (-(cosh (x 0))) (-(cosh (x 2))) (-(cosh (x 0))) 1 (-(cosh (x 4))) (-(cosh (x 2))) (-(cosh (x 4))) 1 = -Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4))
    unfold minor3 Gram.face
    ring
  · change (-1)^(3+3 : ℕ) * minor3 1 (-(cosh (x 0))) (-(cosh (x 1))) (-(cosh (x 0))) 1 (-(cosh (x 3))) (-(cosh (x 1))) (-(cosh (x 3))) 1 = -Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3))
    unfold minor3 Gram.face
    ring

theorem dualGram_diag_pos (x : Six) (hx : x ∈ domain) (i : Fin 4) :
    0 < dualGram x i i := by
  rw [dual_cofactor]
  apply div_pos _ (discr_pos x hx)
  have he (j k l : Fin 6) := Gram.face_pos (ch_ge (x j)) (ch_ge (x k)) (ch_ge (x l))
  rw [adj_diag,neg_neg]
  fin_cases i
  · exact he 3 4 5
  · exact he 1 2 5
  · exact he 0 2 4
  · exact he 0 1 3

theorem dualGram_diff (x : Six) (hx : x ∈ domain) (i j : Fin 4) :
    DifferentiableAt ℝ (fun z => dualGram z i j) x := by
  have hd : DifferentiableAt ℝ discr x := by
    unfold discr Local.disc Gram.delta
    simp only [Function.comp_apply, Real.cosh_eq]
    fun_prop
  have hg (i j) : DifferentiableAt ℝ (fun z => lengthGram z i j) x := by
    by_cases h : i = j
    · simp [h,gram_diag]
    · simp only [gram_entry _ _ _ h, Real.cosh_eq]; fun_prop
  have ha : DifferentiableAt ℝ (fun z => (lengthGram z).adjugate i j) x := by
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three,Matrix.submatrix_apply]
    repeat' first | apply DifferentiableAt.fun_add | apply DifferentiableAt.fun_sub |
      apply DifferentiableAt.fun_mul | apply DifferentiableAt.fun_neg | apply differentiableAt_const | apply hg
  simp only [dual_cofactor,div_eq_mul_inv]
  exact ha.neg.mul (hd.inv (discr_pos x hx).ne')

def picks (x : Six) (k : Fin 6) := (cosh ∘ x) ∘ Slot.perm (Flags.pick k)
def numerator (x : Six) (k : Fin 6) :=
  let v := picks x k
  Gram.num (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
def denom (x : Six) (k : Fin 6) :=
  let v := picks x k
  Gram.face (v 0) (v 1) (v 3) * Gram.face (v 0) (v 2) (v 4)

set_option maxHeartbeats 3000000 in
theorem cofactor_numerator (x : Six) (i j : Fin 4) (hne : i ≠ j) :
    (lengthGram x).adjugate i j = numerator x (oppSlot i j) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> try exact False.elim (hne rfl)
  · change (-1)^(1+0 : ℕ) * minor3 (-(cosh (x 0))) (-(cosh (x 1))) (-(cosh (x 2))) (-(cosh (x 3))) 1 (-(cosh (x 5))) (-(cosh (x 4))) (-(cosh (x 5))) 1 = Gram.num (cosh (x 5)) (cosh (x 1)) (cosh (x 3)) (cosh (x 2)) (cosh (x 4)) (cosh (x 0))
    unfold minor3 Gram.num
    ring
  · change (-1)^(2+0 : ℕ) * minor3 (-(cosh (x 0))) (-(cosh (x 1))) (-(cosh (x 2))) 1 (-(cosh (x 3))) (-(cosh (x 4))) (-(cosh (x 4))) (-(cosh (x 5))) 1 = Gram.num (cosh (x 4)) (cosh (x 3)) (cosh (x 0)) (cosh (x 5)) (cosh (x 2)) (cosh (x 1))
    unfold minor3 Gram.num
    ring
  · change (-1)^(3+0 : ℕ) * minor3 (-(cosh (x 0))) (-(cosh (x 1))) (-(cosh (x 2))) 1 (-(cosh (x 3))) (-(cosh (x 4))) (-(cosh (x 3))) 1 (-(cosh (x 5))) = Gram.num (cosh (x 3)) (cosh (x 0)) (cosh (x 4)) (cosh (x 1)) (cosh (x 5)) (cosh (x 2))
    unfold minor3 Gram.num
    ring
  · change (-1)^(0+1 : ℕ) * minor3 (-(cosh (x 0))) (-(cosh (x 3))) (-(cosh (x 4))) (-(cosh (x 1))) 1 (-(cosh (x 5))) (-(cosh (x 2))) (-(cosh (x 5))) 1 = Gram.num (cosh (x 5)) (cosh (x 1)) (cosh (x 3)) (cosh (x 2)) (cosh (x 4)) (cosh (x 0))
    unfold minor3 Gram.num
    ring
  · change (-1)^(2+1 : ℕ) * minor3 1 (-(cosh (x 1))) (-(cosh (x 2))) (-(cosh (x 0))) (-(cosh (x 3))) (-(cosh (x 4))) (-(cosh (x 2))) (-(cosh (x 5))) 1 = Gram.num (cosh (x 2)) (cosh (x 0)) (cosh (x 1)) (cosh (x 4)) (cosh (x 5)) (cosh (x 3))
    unfold minor3 Gram.num
    ring
  · change (-1)^(3+1 : ℕ) * minor3 1 (-(cosh (x 1))) (-(cosh (x 2))) (-(cosh (x 0))) (-(cosh (x 3))) (-(cosh (x 4))) (-(cosh (x 1))) 1 (-(cosh (x 5))) = Gram.num (cosh (x 1)) (cosh (x 2)) (cosh (x 0)) (cosh (x 5)) (cosh (x 3)) (cosh (x 4))
    unfold minor3 Gram.num
    ring
  · change (-1)^(0+2 : ℕ) * minor3 (-(cosh (x 0))) 1 (-(cosh (x 4))) (-(cosh (x 1))) (-(cosh (x 3))) (-(cosh (x 5))) (-(cosh (x 2))) (-(cosh (x 4))) 1 = Gram.num (cosh (x 4)) (cosh (x 3)) (cosh (x 0)) (cosh (x 5)) (cosh (x 2)) (cosh (x 1))
    unfold minor3 Gram.num
    ring
  · change (-1)^(1+2 : ℕ) * minor3 1 (-(cosh (x 0))) (-(cosh (x 2))) (-(cosh (x 1))) (-(cosh (x 3))) (-(cosh (x 5))) (-(cosh (x 2))) (-(cosh (x 4))) 1 = Gram.num (cosh (x 2)) (cosh (x 0)) (cosh (x 1)) (cosh (x 4)) (cosh (x 5)) (cosh (x 3))
    unfold minor3 Gram.num
    ring
  · change (-1)^(3+2 : ℕ) * minor3 1 (-(cosh (x 0))) (-(cosh (x 2))) (-(cosh (x 0))) 1 (-(cosh (x 4))) (-(cosh (x 1))) (-(cosh (x 3))) (-(cosh (x 5))) = Gram.num (cosh (x 0)) (cosh (x 1)) (cosh (x 2)) (cosh (x 3)) (cosh (x 4)) (cosh (x 5))
    unfold minor3 Gram.num
    ring
  · change (-1)^(0+3 : ℕ) * minor3 (-(cosh (x 0))) 1 (-(cosh (x 3))) (-(cosh (x 1))) (-(cosh (x 3))) 1 (-(cosh (x 2))) (-(cosh (x 4))) (-(cosh (x 5))) = Gram.num (cosh (x 3)) (cosh (x 0)) (cosh (x 4)) (cosh (x 1)) (cosh (x 5)) (cosh (x 2))
    unfold minor3 Gram.num
    ring
  · change (-1)^(1+3 : ℕ) * minor3 1 (-(cosh (x 0))) (-(cosh (x 1))) (-(cosh (x 1))) (-(cosh (x 3))) 1 (-(cosh (x 2))) (-(cosh (x 4))) (-(cosh (x 5))) = Gram.num (cosh (x 1)) (cosh (x 2)) (cosh (x 0)) (cosh (x 5)) (cosh (x 3)) (cosh (x 4))
    unfold minor3 Gram.num
    ring
  · change (-1)^(2+3 : ℕ) * minor3 1 (-(cosh (x 0))) (-(cosh (x 1))) (-(cosh (x 0))) 1 (-(cosh (x 3))) (-(cosh (x 2))) (-(cosh (x 4))) (-(cosh (x 5))) = Gram.num (cosh (x 0)) (cosh (x 1)) (cosh (x 2)) (cosh (x 3)) (cosh (x 4)) (cosh (x 5))
    unfold minor3 Gram.num
    ring

set_option maxHeartbeats 5000000 in
theorem cofactor_denominator (x : Six) (i j : Fin 4) (hne : i ≠ j) :
    (lengthGram x).adjugate i i * (lengthGram x).adjugate j j = denom x (oppSlot i j) := by
  rw [adj_diag,adj_diag,neg_mul_neg]
  fin_cases i <;> fin_cases j <;> try exact False.elim (hne rfl)
  · change Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5)) * Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)) =
      Gram.face (cosh (x 5)) (cosh (x 1)) (cosh (x 2)) * Gram.face (cosh (x 5)) (cosh (x 3)) (cosh (x 4))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5)) * Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4)) =
      Gram.face (cosh (x 4)) (cosh (x 3)) (cosh (x 5)) * Gram.face (cosh (x 4)) (cosh (x 0)) (cosh (x 2))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5)) * Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3)) =
      Gram.face (cosh (x 3)) (cosh (x 0)) (cosh (x 1)) * Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)) * Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5)) =
      Gram.face (cosh (x 5)) (cosh (x 1)) (cosh (x 2)) * Gram.face (cosh (x 5)) (cosh (x 3)) (cosh (x 4))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)) * Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4)) =
      Gram.face (cosh (x 2)) (cosh (x 0)) (cosh (x 4)) * Gram.face (cosh (x 2)) (cosh (x 1)) (cosh (x 5))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)) * Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3)) =
      Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)) * Gram.face (cosh (x 1)) (cosh (x 0)) (cosh (x 3))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4)) * Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5)) =
      Gram.face (cosh (x 4)) (cosh (x 3)) (cosh (x 5)) * Gram.face (cosh (x 4)) (cosh (x 0)) (cosh (x 2))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4)) * Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)) =
      Gram.face (cosh (x 2)) (cosh (x 0)) (cosh (x 4)) * Gram.face (cosh (x 2)) (cosh (x 1)) (cosh (x 5))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4)) * Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3)) =
      Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3)) * Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3)) * Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5)) =
      Gram.face (cosh (x 3)) (cosh (x 0)) (cosh (x 1)) * Gram.face (cosh (x 3)) (cosh (x 4)) (cosh (x 5))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3)) * Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)) =
      Gram.face (cosh (x 1)) (cosh (x 2)) (cosh (x 5)) * Gram.face (cosh (x 1)) (cosh (x 0)) (cosh (x 3))
    unfold Gram.face
    ring
  · change Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3)) * Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4)) =
      Gram.face (cosh (x 0)) (cosh (x 1)) (cosh (x 3)) * Gram.face (cosh (x 0)) (cosh (x 2)) (cosh (x 4))
    unfold Gram.face
    ring

end CFMPA.Hessian
