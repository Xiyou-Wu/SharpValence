import Lean_Code.Proofs.Hessian.Coercive
import Lean_Code.Proofs.Hessian.Dual
import Lean_Code.Proofs.Volume.Loss

/-! Uniform separation from the discriminant over the prescribed angle
cube. We use a determinant identity on the interior, so that no
differentiability at a zero angle is required of the inverse. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMPA.Global CFMPA.Volume

private def cosineMatrix (β : Six) := Gram.matrix (cos (β 5)) (cos (β 4)) (cos (β 3))
  (cos (β 2)) (cos (β 1)) (cos (β 0))
private def cosineDet (β : Six) := detC (cos (β 0)) (cos (β 1)) (cos (β 2))
  (cos (β 3)) (cos (β 4)) (cos (β 5))

private theorem cosineMatrix_diag (β : Six) (i : Fin 4) : cosineMatrix β i i = 1 := by
  fin_cases i <;> rfl
private theorem cosineMatrix_off (β : Six) (i j : Fin 4) (h : i ≠ j) :
    cosineMatrix β i j = -cos (β (oppSlot i j)) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (h rfl)

private theorem det_relation (x : Six) (hx : x ∈ domain) :
    let A := dualGram x
    (A 0 0 * A 1 1 * discr x) * (A 2 2 * A 3 3) * cosineDet (angle x) = 1 := by
  let d := fun i => √(dualGram x i i)
  let N := Matrix.diagonal d
  have he : dualGram x = N * cosineMatrix (angle x) * N := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i = j
    · subst j
      rw [cosineMatrix_diag,mul_one,← _root_.sq]
      exact (Real.sq_sqrt (dualGram_diag_pos x hx i).le).symm
    rw [cosineMatrix_off _ _ _ h,angle_dualGram x hx i j h,
      Real.sqrt_mul (dualGram_diag_pos x hx i).le]
    unfold d
    ring
  have ht : (dualGram x).det * (lengthGram x).det = 1 :=
    Matrix.det_nonsing_inv_mul_det _ (gram_unit x hx)
  have hc : (cosineMatrix (angle x)).det = -cosineDet (angle x) :=
    Gram.matrix_det _ _ _ _ _ _
  have hn : N.det^2 = dualGram x 0 0 * dualGram x 1 1 * dualGram x 2 2 * dualGram x 3 3 := by
    rw [Matrix.det_diagonal,← Finset.prod_pow]
    simp only [d,Real.sq_sqrt (dualGram_diag_pos x hx _).le]
    simp [Fin.prod_univ_succ]
    ring
  rw [he,Matrix.det_mul,Matrix.det_mul,hc,gram_det] at ht
  dsimp only
  calc _ = N.det^2 * discr x * cosineDet (angle x) := by rw [hn]; ring
       _ = 1 := by linarith only [ht]

private theorem face_floor {a b c r : ℝ} (hr : 0 ≤ r)
    (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) :
    Gram.face r r r ≤ Gram.face a b c := by
  have hm := mul_le_mul (mul_le_mul ha hb hr (hr.trans ha)) hc hr
    (mul_nonneg (hr.trans ha) (hr.trans hb))
  unfold Gram.face
  linarith [pow_le_pow_left₀ hr ha 2,pow_le_pow_left₀ hr hb 2,pow_le_pow_left₀ hr hc 2]

private theorem diag_prod_floor (x : Six) (i j : Fin 4) (hne : i ≠ j) (hd : 0 < discr x) :
    16 ≤ dualGram x i i * dualGram x j j * discr x ^ 2 := by
  rw [dual_cofactor,dual_cofactor,div_mul_div_comm,neg_mul_neg,cofactor_denominator x i j hne,
    ← _root_.sq,div_mul_cancel₀ _ (pow_pos hd 2).ne']
  have hh (a b c) : 4 ≤ Gram.face (picks x (oppSlot i j) a) (picks x (oppSlot i j) b)
      (picks x (oppSlot i j) c) := by
    apply le_trans _ (face_floor zero_le_one (ch_ge _) (ch_ge _) (ch_ge _))
    norm_num [Gram.face]
  exact (by norm_num : (16:ℝ) ≤ 4*4).trans
    (mul_le_mul (hh 0 1 3) (hh 0 2 4) (by norm_num) (by linarith [hh 0 1 3]))

theorem discr_floor (x : Six) (hx : x ∈ domain) (hp : Pos7 (angle x)) :
    2 < discr x := by
  have hb (i : Fin 6) := (cos_bound ⟨(hp i).1.le,(hp i).2⟩).le
  have he : 1 ≤ cosineDet (angle x) := by
    refine le_trans ?_ (detC_floor le_rfl (hb 0) (hb 1) (hb 2) (hb 3) (hb 4)
      (hb 5) (cos_le_one _) (cos_le_one _) (cos_le_one _)).2
    norm_num
  have hd := discr_pos x hx
  by_contra! h
  have h1 : 8 ≤ dualGram x 0 0 * dualGram x 1 1 * discr x := by
    have hh := diag_prod_floor x 0 1 (by decide) hd
    linarith only [hh,mul_le_mul_of_nonneg_left h
      (mul_nonneg (mul_pos (dualGram_diag_pos x hx 0) (dualGram_diag_pos x hx 1)).le hd.le)]
  have h2 : 4 ≤ dualGram x 2 2 * dualGram x 3 3 := by
    have hh := diag_prod_floor x 2 3 (by decide) hd
    linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 2)
      (mul_pos (dualGram_diag_pos x hx 2) (dualGram_diag_pos x hx 3)).le]
  have h12 := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hh := mul_le_mul h12 he zero_le_one ((by norm_num : (0:ℝ) ≤ 8*4).trans h12)
  rw [det_relation x hx] at hh
  norm_num at hh

private theorem dual_upper {x y u v p q : ℝ}
    (hx : x ∈ Icc (28/45:ℝ) 1) (hy : y ∈ Icc (28/45:ℝ) 1)
    (hu : u ∈ Icc (28/45:ℝ) 1) (hv : v ∈ Icc (28/45:ℝ) 1)
    (hp : p ∈ Icc (28/45:ℝ) 1) (hq : q ∈ Icc (28/45:ℝ) 1) :
    dual x y u v p q ≤ 10 := by
  have hf {a b c : ℝ} (ha : 28/45 ≤ a) (hb : 28/45 ≤ b) (hc : 28/45 ≤ c) :
      1/2 ≤ Gram.face a b c :=
    le_trans (by norm_num [Gram.face]) (face_floor (by norm_num) ha hb hc)
  have hl := hf hx.1 hy.1 hu.1
  have hr := hf hx.1 hv.1 hp.1
  have hs : 1/2 ≤ √(Gram.face x y u * Gram.face x v p) := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact mul_le_mul hl hr (by norm_num) (by linarith)
  have hm {a b : ℝ} (ha : a ∈ Icc (28/45:ℝ) 1) (hb : b ∈ Icc (28/45:ℝ) 1) :
      a * b ≤ 1 := mul_le_one₀ ha.2 (by linarith [hb.1]) hb.2
  have h1 : x*(y*p+v*u) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left (add_le_add (hm hy hp) (hm hv hu)) (by linarith [hx.1])).trans
    linarith [hx.2]
  have h2 : (1-x^2)*q ≤ 1 := by
    apply mul_le_one₀ (by nlinarith) (by linarith [hq.1]) hq.2
  rw [dual,div_le_iff₀ (by linarith : 0 < √(Gram.face x y u * Gram.face x v p))]
  unfold Gram.num
  linarith [hm hy hv,hm hu hp]

theorem ordinary_bound (x : Six) (hx : x ∈ domain) (hp : Pos7 (angle x)) (i : Fin 6) :
    cosh (x i) ≤ 10 := by
  have h (j : Fin 6) : cos (angle x j) ∈ Icc (28/45:ℝ) 1 :=
    ⟨(cos_bound ⟨(hp j).1.le,(hp j).2⟩).le,cos_le_one _⟩
  rw [← recover_block x hx.1 hx.2 i,dual_recover (cube_of_pos7 hp) i]
  exact dual_upper (h _) (h _) (h _) (h _) (h _) (h _)

end CFMPA.Hessian
