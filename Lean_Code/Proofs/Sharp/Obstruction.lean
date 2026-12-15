import Lean_Code.Proofs.Global.Gradient
import Lean_Code.Proofs.Bridge

/-! A lower Hessian bound in one incident tetrahedron per edge gives
a strictly positive outward derivative on a small sphere. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Cell CFMP7.Spec CFMP7.Realization CFMPA.Global Set Real
open scoped Classical

private def diff (x v : Six) := evalAngle (x+v) v - evalAngle x v

private theorem diff_nonneg {x v : Six} (hx : x ∈ orthant) (hv : x+v ∈ orthant) :
    0 ≤ diff x v := by
  have ha := cov_support 0 hx hv
  have hb := cov_support 0 hv hx
  rw [add_sub_cancel_left,angleForm_apply] at ha
  rw [show x-(x+v) = -v by abel,map_neg,angleForm_apply] at hb
  unfold diff evalAngle
  linarith

private theorem diff_lower {x v : Six} {r μ : ℝ} (i : Fin 6)
    (hr : 0 < r) (hm : 0 < μ) (hv : ‖v‖ ≤ r) (he : |v i| = r)
    (hH : ∀ y w : Six, ‖y - x‖ ≤ r → μ * (w i)^2 ≤ J y w w) :
    μ * r^2 ≤ diff x v := by
  let m := μ * r^2
  have hm' : 0 < m := mul_pos hm (sq_pos_of_pos hr)
  have he' : (v i)^2 = r^2 := by rw [← he, sq_abs]
  have low (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : m ≤ J (x+t • v) v v := by
    have hh : ‖x+t • v-x‖ ≤ r := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
    simpa only [m, he'] using hH _ v hh
  have hdom (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x+t • v ∈ Hessian.domain := by
    by_contra h
    have hh := low t ht
    rw [J, if_neg h] at hh
    exact hm'.not_ge hh
  have hmono : MonotoneOn (fun t : ℝ => evalAngle (x+t • v) v - t*m) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => J (x+t • v) v v - m)
      (((eval_cont v).comp (by fun_prop)).sub (by fun_prop)).continuousOn
    · intro t ht
      apply HasDerivAt.hasDerivWithinAt
      simpa only [one_mul] using
        (J_line_deriv x v v (hdom t (interior_subset ht))).sub ((hasDerivAt_id' t).mul_const m)
    · exact fun t ht => sub_nonneg.mpr (low t (interior_subset ht))
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [zero_smul,add_zero,one_smul,zero_mul,sub_zero,one_mul] at h
  exact le_sub_comm.mp h

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

private theorem force_gap (C V : Edge P → ℝ) :
    force P (C+V) V - force P C V = ∑ t, diff (pull P C t) (pull P V t) := by
  simp only [diff,Finset.sum_sub_distrib, force_apply,theta,sub_mul]
  have he (K : Edge P → ℝ) :
      ∑ t, evalAngle (pull P K t) (pull P V t) =
        ∑ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ K) s) * V e := by
    calc
      _ = ∑ t, angleForm (pull P K t) (pull P V t) := by simp [angleForm_apply,evalAngle]
      _ = _ := by rw [form_total]; exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [he C, show (∑ t, evalAngle (pull P C t + pull P V t) (pull P V t)) =
      ∑ t, evalAngle (pull P (C+V) t) (pull P V t) by rfl, he]
  ring

private theorem residual_bound (C V : Edge P → ℝ) {r μ : ℝ}
    (hr : 0 < r) (hv : ‖V‖ = r)
    (hres : ∑ e, |theta P C e - 2*π| < μ * r) :
    - (μ * r^2) < force P C V := by
  have h : |force P C V| < μ * r^2 := by
    rw [force_apply, pow_two,← mul_assoc]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hres hr)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm V e).trans_eq hv) (abs_nonneg _)
  exact (abs_lt.mp h).1

theorem force_outward_on_sphere (C : Edge P → ℝ) (r μ : ℝ) (hr : 0 < r) (hm : 0 < μ)
    (hc : ∀ e, r < C e) (hres : ∑ e, |theta P C e - 2*π| < μ * r)
    (hH : ∀ e, ∃ t i, read P (t,i) = e ∧ ∀ x v : Six,
      ‖x - pull P C t‖ ≤ r → μ*(v i)^2 ≤ J x v v)
    (V : Edge P → ℝ) (hv : ‖V‖ = r) : 0 < force P (C+V) V := by
  have hu : 0 ≤ C+V := by
    intro e
    have hh : |V e| ≤ r := (norm_le_pi_norm V e).trans_eq hv
    change (0:ℝ) ≤ C e + V e
    linarith [(abs_le.mp hh).1,hc e]
  obtain ⟨e,he⟩ : ∃ e, |V e| = r := by
    by_contra! h
    have hn : ‖V‖ < r := (pi_norm_lt_iff hr).mpr fun e =>
      lt_of_le_of_ne ((norm_le_pi_norm V e).trans_eq hv) (h e)
    exact hn.ne hv
  obtain ⟨t,i,hi,hbound⟩ := hH e
  have hpull : ‖pull P V t‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr.le).mpr fun j => (norm_le_pi_norm V _).trans_eq hv
  have htop : |pull P V t i| = r := by rw [pull,hi,he]
  have hsum : μ * r^2 ≤ force P (C+V) V - force P C V := by
    rw [force_gap]
    refine (diff_lower i hr hm hpull htop hbound).trans ?_
    exact Finset.single_le_sum (f := fun u => diff (pull P C u) (pull P V u))
      (fun u _ => diff_nonneg (fun _ => (hr.trans (hc _)).le) (fun _ => hu _))
      (Finset.mem_univ _)
  linarith only [hsum, residual_bound P C V hr hv hres]

end CFMPA.Sharp
