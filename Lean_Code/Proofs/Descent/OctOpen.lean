import Lean_Code.Proofs.KleinMap
import Lean_Code.Foundations.Descent.AmbientMetric

/-! R2 line 116. The half-truncated simplex is the actual octahedron
in the integral defining v8. Coordinates of an old edge collapse to
an ideal corner. Each of the eight faces is a simplex on three signed
coordinate vectors. -/
noncomputable section
namespace CFMPA.Oct.Opening
open CFMPA.Density CFMP7 CFMP7.Realization Set Real
open scoped Classical

def wt (y : Param) : Vec := point (inv y)
def body (x : Vec) : Param := klein (fun k => x k.succ)
def prod (y z : Param) := ∑ k, y k * z k

theorem total (y : Param) : ∑ i, wt y i = 1 := point_total _

theorem wt_body (x : Vec) (h : ∑ i, x i = 1) : wt (body x) = x := by
  rw [body,wt,left_inv]
  funext i
  fin_cases i
  · simp [Fin.sum_univ_succ] at h
    simp [point];linarith
  all_goals rfl

theorem body_wt (y : Param) : body (wt y) = y := by
  unfold body wt
  simp only [point_succ]
  exact right_inv _

theorem wt_injective : Function.Injective wt :=
  Function.LeftInverse.injective body_wt

theorem wt_mem (y : Param) : y ∈ oct ↔ ∀ i, wt y i ∈ Icc 0 (1/2 : ℝ) := by
  rw [← mem_oct]
  apply forall_congr'
  intro i
  change (0 ≤ wt y i ∧ (1+1)*wt y i ≤ 1) ↔ (0 ≤ wt y i ∧ wt y i ≤ 1/2)
  exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith)

theorem prod_wt (y z : Param) : prod y z = 4 * (∑ i, wt y i * wt z i) - 1 := by
  simp [prod,wt,inv,point,Fin.sum_univ_succ]
  ring

def axis (k : Fin 3) (a : ℝ) : Param := Pi.single k a

def tip : Fin 6 → Param := ![axis 0 1,axis 1 1,axis 2 1,axis 2 (-1),axis 1 (-1),axis 0 (-1)]

theorem weight_tip (u : Fin 6) (i : Idx) :
    wt (tip u) i = if (Slot.endpoints u).1 = i ∨ (Slot.endpoints u).2 = i then 1/2 else 0 := by
  fin_cases u <;> fin_cases i <;>
    simp +decide [wt,tip,axis,point,inv,Matrix.cons_val_two] <;> norm_num

theorem tip_mem (u : Fin 6) : tip u ∈ oct := by
  rw [wt_mem]
  intro i
  rw [weight_tip];split <;> norm_num

theorem tip_ideal (u : Fin 6) : prod (tip u) (tip u) = 1 := by
  fin_cases u <;> norm_num [prod,tip,axis,Fin.sum_univ_succ,Pi.single_apply]

theorem tip_pair (i j : Idx) (ne : i ≠ j) (l : Idx) :
    wt (tip (Glue.index i j)) l = if i = l ∨ j = l then 1/2 else 0 := by
  have H : ∀ i j l, i ≠ j → ((Slot.endpoints (Glue.index i j)).1 = l ∨
      (Slot.endpoints (Glue.index i j)).2 = l ↔ i = l ∨ j = l) := by decide
  simp only [weight_tip,H _ _ _ ne]

theorem tip_injective : Function.Injective tip := by
  have h : ∀ u v, (∀ i, ((Slot.endpoints u).1 = i ∨ (Slot.endpoints u).2 = i) ↔
      ((Slot.endpoints v).1 = i ∨ (Slot.endpoints v).2 = i)) → u = v := by decide
  intro u v e
  apply h
  intro i
  have he := congrFun (congrArg wt e) i
  rw [weight_tip,weight_tip] at he
  split_ifs at he <;> first | tauto | norm_num at he

theorem ideal_corners {y : Param} (hy : y ∈ oct) : prod y y = 1 ↔ ∃ u, tip u = y := by
  constructor
  · intro hp
    have e : (∑ i, wt y i * (1/2 - wt y i)) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total]
      rw [prod_wt] at hp
      linarith
    have k (i) := (wt_mem y).mp hy i
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (k i).1 (sub_nonneg.mpr (k i).2))).mp e
    let B (i : Idx) := decide (wt y i ≠ 0)
    have w (i) : wt y i = if B i then 1/2 else 0 := by
      simp only [B,decide_eq_true_eq]
      rcases mul_eq_zero.mp (z i (Finset.mem_univ _)) with h|h
      · simp [h]
      have h' := (sub_eq_zero.mp h).symm
      rw [h'];norm_num
    have hb : (∑ i, if B i then 1 else 0 : ℕ) = 2 := by
      have hh : (∑ i, if B i then (1:ℝ) else 0) = 2 := by
        calc
          _ = ∑ i, 2 * wt y i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [w i];split <;> norm_num
          _ = _ := by rw [← Finset.mul_sum,total,mul_one]
      exact_mod_cast hh
    have hit : ∀ B : Idx → Bool, (∑ i, if B i then 1 else 0 : ℕ) = 2 →
        ∃ u, ∀ i, B i ↔ (Slot.endpoints u).1 = i ∨ (Slot.endpoints u).2 = i := by decide
    obtain ⟨u,hu⟩ := hit B hb
    refine ⟨u,wt_injective (funext fun i => ?_)⟩
    rw [weight_tip,w i];simp only [hu]
  rintro ⟨u,rfl⟩
  exact tip_ideal u

end CFMPA.Oct.Opening
