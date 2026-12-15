import Lean_Code.Proofs.Descent.Flux
import Lean_Code.Proofs.Global.Field

/-! The two-dimensional projective divergence on a polar face, in its
actual eliminated-coordinate chart. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set Finset

variable (A : Realization.Gram) (b : Vec) (i : Fin 3) (u : Vec)
def slope (k : Fin 2) := dir (i.succAbove k) - (grad b (i.succAbove k) / grad b i) • dir i

def numY (y : Slice) (k : Fin 2) := u (i.succAbove k).succ - y k * total u
def Y (y : Slice) (k : Fin 2) := numY i u y k / q A (graph b i y)
def dY (y : Slice) (k : Fin 2) :=
  (-total u * q A (graph b i y) + 2 * numY i u y k *
    form A (slope b i k) (point (graph b i y))) / q A (graph b i y)^2

theorem point_graph_succ (y : Slice) (k : Fin 2) :
    point (graph b i y) (i.succAbove k).succ = y k := by
  have he (j : Fin 3) : point (graph b i y) j.succ = graph b i y j := by fin_cases j <;> rfl
  rw [he,graph,line_other]

theorem graph_shift (y : Slice) (k : Fin 2) (z : ℝ) :
    point (graph b i (y + z • (Pi.single k 1 : Slice))) =
      point (graph b i y) + z • slope b i k := by
  have hh : height b i (y + z • (Pi.single k 1 : Slice)) =
      height b i y + -(z * (grad b (i.succAbove k) / grad b i)) := by
    simp [height, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]
    ring
  have he : graph b i (y + z • (Pi.single k 1 : Slice)) =
      graph b i y + z • (Pi.single (i.succAbove k) 1 : Param) +
        -(z * (grad b (i.succAbove k) / grad b i)) • (Pi.single i 1 : Param) := by
    ext j
    refine i.succAboveCases ?_ (fun r => ?_) j
    · simp [graph,hh,Ne.symm (i.succAbove_ne k)]
    simp [graph,Pi.single_apply,Fin.succAbove_right_injective.eq_iff]
  rw [he,point_line,point_line,slope,smul_sub,smul_smul,neg_smul]
  abel

theorem Y_eq (y : Slice) :
    Y A b i u y = drop i (fun j => (u j.succ - point (graph b i y) j.succ * total u) /
        q A (graph b i y)) := by
  ext k
  change _ = (u (i.succAbove k).succ - point (graph b i y) (i.succAbove k).succ * total u) / _
  rw [point_graph_succ]; rfl

theorem Y_deriv (y : Slice) (hy : y ∈ graph b i ⁻¹' region A) (k : Fin 2) :
    HasDerivAt (fun z : ℝ => Y A b i u (y + z • (Pi.single k 1 : Slice)) k)
      (dY A b i u y k) 0 := by
  let L := fun z : ℝ => y + z • (Pi.single k 1 : Slice)
  have h0 : L 0 = y := by simp [L]
  have hn : HasDerivAt (fun z => numY i u (L z) k) (-total u) 0 := by
    simpa [numY,L] using ((((hasDerivAt_id' (0:ℝ)).const_add (y k)).mul_const
      (total u)).const_sub (u (i.succAbove k).succ))
  have hd : HasDerivAt (fun z => q A (graph b i (L z)))
      (-(2 * form A (slope b i k) (point (graph b i y)))) 0 := by
    simp only [L,q,graph_shift]
    exact (form_line A _ _).neg
  convert hn.fun_div hd (by rw [h0]; exact (q_pos A hy).ne') using 1
  rw [h0,dY]; ring

theorem graph_num_cont (k : Fin 2) : Continuous (fun y => numY i u y k) :=
  continuous_const.sub ((continuous_apply k).mul continuous_const)

theorem graph_row_cont (k : Idx) : Continuous (fun y => row A (point (graph b i y)) k) :=
  continuous_finset_sum _ (fun j _ => (((continuous_apply j).comp point_cont).comp
    (graph_cont b i)).mul continuous_const)

theorem graph_q_cont : Continuous (fun y => q A (graph b i y)) :=
  (continuous_finset_sum _ (fun j _ => (((continuous_apply j).comp point_cont).comp
    (graph_cont b i)).mul (graph_row_cont A b i j))).neg

theorem Y_cont : ContinuousOn (Y A b i u) (graph b i ⁻¹' region A) := by
  apply continuousOn_pi.mpr
  intro k
  exact (graph_num_cont i u k).continuousOn.div (graph_q_cont A b i).continuousOn
    (fun y hy => (q_pos A hy).ne')

theorem dY_cont : ContinuousOn (dY A b i u) (graph b i ⁻¹' region A) := by
  apply continuousOn_pi.mpr
  intro k
  have hc : Continuous (fun y => form A (slope b i k) (point (graph b i y))) :=
    continuous_finset_sum _ (fun j _ => continuous_const.mul (graph_row_cont A b i j))
  exact ((continuous_const.mul (graph_q_cont A b i)).add
    ((continuous_const.mul (graph_num_cont i u k)).mul hc)).continuousOn.div
    ((graph_q_cont A b i).pow 2).continuousOn (fun y hy => (sq_pos_of_pos (q_pos A hy)).ne')

theorem sum_coord (p : Param) (r : Vec) :
    (∑ j : Fin 3, (u j.succ - point p j.succ * total u) * grad r j) =
      u ⬝ᵥ r - total u * level r p := by
  simp [dotProduct,level,point,grad,total,Fin.sum_univ_succ]
  ring

theorem plane_contraction (hb : grad b i ≠ 0) (hu : u ⬝ᵥ b = 0) (y : Slice) (r : Vec) :
    (∑ k, numY i u y k * (grad r (i.succAbove k) -
      grad r i / grad b i * grad b (i.succAbove k))) =
    u ⬝ᵥ r - total u * level r (graph b i y) := by
  have H (s : Vec) := sum_coord u (graph b i y) s
  specialize H b
  rw [Fin.sum_univ_succAbove _ i,hu,level_graph hb,mul_zero,sub_zero] at H
  simp only [point_graph_succ] at H
  rw [← sum_coord,Fin.sum_univ_succAbove _ i]
  simp only [point_graph_succ,numY,mul_sub,Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] at H ⊢
  field_simp
  linear_combination -grad r i * H

theorem slope_dot (k : Fin 2) (r : Vec) :
    slope b i k ⬝ᵥ r = grad r (i.succAbove k) - grad r i / grad b i * grad b (i.succAbove k) := by
  have hd (j : Fin 3) : dir j ⬝ᵥ r = grad r j := by
    fin_cases j <;> simp [dir,dotProduct,Fin.sum_univ_succ,grad] <;> ring
  rw [slope,sub_dotProduct,smul_dotProduct,hd,hd,smul_eq_mul]
  ring

theorem sum_dY (hb : grad b i ≠ 0) (hu : u ⬝ᵥ b = 0) (y : Slice) :
    (∑ k, dY A b i u y k) =
      2 * form A u (point (graph b i y)) / q A (graph b i y)^2 := by
  let p := graph b i y
  have hs : (∑ k, numY i u y k * form A (slope b i k) (point p)) =
      form A u (point p) - total u * form A (point p) (point p) := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => congrArg (numY i u y k * ·)
      (slope_dot b i k (row A (point p)))) (plane_contraction b i u hb hu y _)
  simp only [dY,← sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc,← Finset.mul_sum]
  simp only [p] at hs
  rw [hs,q]
  ring

end CFMPA.Density.Flux
