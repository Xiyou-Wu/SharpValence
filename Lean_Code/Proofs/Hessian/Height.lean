import Lean_Code.Proofs.Global.Simplex

/-! Joint continuity and velocity of the truncation height in a fixed chart. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian Real

def moveH (x v : Six) (k : Idx) (t : ℝ) (y : Slice) :=
  height (lengthGram (x + t • v) k) (coordinate k) y
def moveD (x v : Six) (k : Idx) (t : ℝ) (y : Slice) :=
  -level (gramD (x + t • v) v k) (graph (lengthGram (x + t • v) k) (coordinate k) y) /
    grad (lengthGram (x + t • v) k) (coordinate k)

theorem move_ne (x : Six) (k : Idx) : grad (lengthGram x k) (coordinate k) ≠ 0 := by
  induction k using Fin.cases with
  | zero =>
    change lengthGram x 0 1 - lengthGram x 0 0 ≠ 0
    rw [gram_diag,gram_entry _ _ _ (by decide)]
    linarith [cosh_pos (x (Glue.index 0 1))]
  | succ j =>
    change lengthGram x j.succ j.succ - lengthGram x j.succ 0 ≠ 0
    rw [gram_diag,gram_entry _ _ _ (Fin.succ_ne_zero _)]
    linarith [cosh_pos (x (Glue.index j.succ 0))]

private theorem cont_row (x v : Six) (k : Idx) :
    Continuous (fun p : ℝ × Slice => lengthGram (x + p.1 • v) k) :=
  continuous_pi fun i => (gram_smooth x v k i).continuous.comp continuous_fst

private theorem cont_rate (x v : Six) (k : Idx) :
    Continuous (fun p : ℝ × Slice => gramD (x + p.1 • v) v k) := by
  apply continuous_pi
  intro i
  simp only [gramD,Matrix.of_apply]
  by_cases e : k = i
  · simp [e]; exact continuous_const
  · simp only [if_neg e]
    fun_prop

theorem moveH_cont (x v : Six) (k : Idx) : Continuous (Function.uncurry (moveH x v k)) := by
  have hc := cont_row x v k
  unfold Function.uncurry moveH height
  apply Continuous.div _ _ (fun p => move_ne _ _)
  · unfold grad
    fun_prop
  · unfold grad
    fun_prop

theorem moveD_cont (x v : Six) (k : Idx) : Continuous (Function.uncurry (moveD x v k)) := by
  have hc := cont_row x v k
  have hd := cont_rate x v k
  have hh := moveH_cont x v k
  unfold Function.uncurry moveD graph
  simp only [level_line]
  apply Continuous.div _ _ (fun p => move_ne _ _)
  · unfold Function.uncurry moveH at hh
    unfold grad
    fun_prop
  · unfold grad
    fun_prop

private theorem row_deriv (x v : Six) (k i : Idx) (t : ℝ) :
    HasDerivAt (fun z : ℝ => lengthGram (x + z • v) k i) (gramD (x + t • v) v k i) t := by
  by_cases h : k = i
  · subst i
    simp only [gram_diag, gramD, Matrix.of_apply, if_true]
    exact hasDerivAt_const _ _
  · simp only [gram_entry _ k i h, gramD, Matrix.of_apply, if_neg h]
    simpa [neg_mul] using ((Gram.cosh_deriv ((x + t • v) (Glue.index k i))).comp t
      (hasDerivAt_pi.mp (((hasDerivAt_id' t).smul_const v).const_add x) (Glue.index k i))).neg

theorem moveH_deriv (x v : Six) (k : Idx) (t : ℝ) (y : Slice) :
    HasDerivAt (fun z => moveH x v k z y) (moveD x v k t y) t := by
  let B := fun z : ℝ => lengthGram (x + z • v) k
  let D := gramD (x + t • v) v k
  let i := coordinate k
  have hg (j : Fin 3) : HasDerivAt (fun z => grad (B z) j) (grad D j) t :=
    (row_deriv x v k j.succ t).sub (row_deriv x v k 0 t)
  have he := ((row_deriv x v k 0 t).add (HasDerivAt.fun_sum (u := Finset.univ)
    fun j _ => (hg (i.succAbove j)).mul_const (y j))).neg.div (hg i) (move_ne _ _)
  unfold moveD graph
  rw [level_line,height]
  convert he using 1
  dsimp only [Pi.neg_apply,Pi.add_apply,B,D,i]
  have hn := move_ne (x + t • v) k
  field_simp
  ring

end CFMPA.Density.Flux
