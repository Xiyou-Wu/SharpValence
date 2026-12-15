import Lean_Code.Proofs.Sharp.Ring

/-! R2 §7. Orientation across a specified adjacent tile, with no choice
of a substitute neighbor. Adapted from CFMP7.Descent.TileAcross. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open scoped Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n}

theorem coord_negative (ha : ∀ j, Ordinary (t j).A) (sep : SeparateTiles t)
    {j k : J} (ne : j ≠ k) {σ : Equiv.Perm Idx} {i : Idx}
    (h : ∀ l, l ≠ i → (t k).label (σ l) = (t j).label l) :
    (t j).coord (ha j) (n ((t k).label (σ i))) i < 0 := by
  let w := (t j).coord (ha j) (n ((t k).label (σ i)))
  have nonzero : w i ≠ 0 := by
    intro hz
    have e := coord_across (ha j) (ha k) h (n ((t j).label i)) i
    unfold w at hz
    simp [Tile.coord_col,hz] at e
  by_contra! hle
  have pos : 0 < w i := hle.lt_of_ne (Ne.symm nonzero)
  let v : Vec := fun l => if σ.symm l = i then 1 else 1 + |w (σ.symm l)|
  have pv (l) : 0 < v l := by unfold v;split <;> positivity
  let z := (t k).F v
  have eq : (t k).coord (ha k) z = v := ((t k).basis (ha k)).symm_apply_apply _
  have pz (l) : 0 < (t j).coord (ha j) z l := by
    rw [coord_across (ha j) (ha k) h,eq]
    change 0 < (if l = i then 0 else v (σ l)) + v (σ i) * w l
    by_cases e : l = i
    · subst l;simpa [v] using pos
    simp [v,e]
    linarith [neg_le_abs (w l)]
  exact sep j k ne _ _ pz pv (((t j).basis (ha j)).apply_symm_apply _)

private theorem det_basis (u v x y : V4) (a b c d : ℝ) :
    Ball.det4 u v y (a • u + b • v + c • x + d • y) = -c * Ball.det4 u v x y := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![1,0,0,0; 0,1,0,0; 0,0,0,1; a,b,c,d]
  have h : Matrix.of ![u,v,y,a • u + b • v + c • x + d • y] =
      M * Matrix.of ![u,v,x,y] := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_four,M]
  have hd : M.det = -c := by
    rw [Matrix.det_succ_row_zero]
    simp [M,Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
  unfold Ball.det4
  rw [h,Matrix.det_mul,hd]

theorem det_face (ha : ∀ j, Ordinary (t j).A) (sep : SeparateTiles t)
    {j k : J} (ne : j ≠ k) {σ : Equiv.Perm Idx} {a b : Equiv.Perm Idx}
    (h : ∀ l, l ≠ a 2 → (t k).label (σ l) = (t j).label l)
    (hb : ∀ l, b l = σ (a (Equiv.swap 2 3 l))) :
    ∃ c : ℝ, 0 < c ∧ tileDet (t k) b = c * tileDet (t j) a := by
  let y := n ((t k).label (σ (a 2)))
  refine ⟨-(t j).coord (ha j) y (a 2),neg_pos.mpr (coord_negative ha sep ne h),?_⟩
  have H := (t j).coord_expansion (ha j) y
  rw [← Equiv.sum_comp a,Fin.sum_univ_four] at H
  unfold tileDet
  rw [hb,hb,hb,hb]
  change Ball.det4 (n ((t k).label (σ (a 0)))) (n ((t k).label (σ (a 1))))
    (n ((t k).label (σ (a 3)))) y = _
  rw [h _ (a.injective.ne (by decide)),h _ (a.injective.ne (by decide)),
    h _ (a.injective.ne (by decide))]
  conv_lhs => arg 4; rw [H]
  exact det_basis _ _ _ _ _ _ _ _

theorem det_swap_axis (u v x y : V4) : Ball.det4 v u x y = -Ball.det4 u v x y := by
  let M := Matrix.of ![u,v,x,y]
  have e : Matrix.of ![v,u,x,y] = M.submatrix (Equiv.swap 0 1) id := by
    ext i j
    fin_cases i <;> rfl
  unfold Ball.det4
  rw [e,Matrix.det_permute,Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  simp [M]

end CFMPA.Sharp
