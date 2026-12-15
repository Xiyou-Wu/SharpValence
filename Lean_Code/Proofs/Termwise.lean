import Lean_Code.Proofs.Envelope

/-! R2 §9. Uniform summation and exact integrals on each cone-angle ray. -/
noncomputable section
namespace CFMPA.Series
open CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open Set Filter Topology Real MeasureTheory

variable {T : Type} [Fintype T] (P : Pairing T)
variable (w : ℕ → Edge P → ℝ) (l : ℝ → Edge P → ℝ)
  (bound : ∀ k e, |w k e| ≤ (1/4:ℝ)^k)
  (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ e, l t e = t * ell P e * ∑' k, w k e * (t^2)^k)

theorem summable_q : Summable (fun k : ℕ => (1/4:ℝ)^k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

include bound in
theorem W_bound (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (e : Edge P) :
    ‖w k e * (t^2)^k‖ ≤ (1/4:ℝ)^k := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t^2)^k)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (sq_nonneg _)
    (pow_le_one₀ ht.1 ht.2))).trans (bound k e)

include bound hl in
theorem branch_cont (e : Edge P) : ContinuousOn (fun t => l t e) (Icc 0 1) := by
  apply ContinuousOn.congr _ (fun t ht => hl t ht e)
  exact (continuousOn_id.mul continuousOn_const).mul
    (continuousOn_tsum (f := fun k t => w k e * (t^2)^k) (fun _ => by fun_prop)
      summable_q (fun k _ ht => W_bound P w bound k ht e))

include bound hl in
theorem single (e : Edge P) :
    HasSum (fun k => (degree P e : ℝ) * (ell P e)^2 * w k e / ((k:ℝ)+1))
      (4 * π * ∫ t : ℝ in (0:ℝ)..1, l t e) := by
  let f := fun (k : ℕ) (t : ℝ) => t * ell P e * (w k e * (t^2)^k)
  have he := ell_pos P e
  have H : HasSum (fun k => ∫ t : ℝ in (0:ℝ)..1, f k t)
      (∫ t : ℝ in (0:ℝ)..1, l t e) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := f) (f := fun t => l t e) (fun k _ => ell P e * (1/4:ℝ)^k)
      (fun k => (show Continuous (f k) by unfold f; fun_prop).aestronglyMeasurable) ?_
      (Eventually.of_forall fun _ _ => summable_q.mul_left _) intervalIntegrable_const ?_
    · intro k
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [show f k t = _ from rfl, norm_mul]
      apply mul_le_mul _ (W_bound P w bound k ⟨ht.1.le,ht.2⟩ e) (norm_nonneg _) he.le
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1.le he.le)]
      exact mul_le_of_le_one_left he.le ht.2
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hu : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    change HasSum (fun n => f n t) (l t e)
    rw [hl _ hu]
    exact ((summable_q.of_norm_bounded (fun k => W_bound P w bound k hu e)).hasSum).mul_left _
  apply (H.mul_left (4*π)).congr_fun
  intro k
  have hfk : f k = fun t => (ell P e * w k e) * t^(2*k+1) := by
    ext t
    rw [pow_succ,pow_mul]
    unfold f
    ring
  rw [hfk,intervalIntegral.integral_const_mul,integral_pow]
  have hd : (degree P e : ℝ) * ell P e = 2*π := mul_div_cancel₀ _ (deg_pos P e).ne'
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  rw [sq,← mul_assoc,hd]
  field_simp
  ring

variable [Fintype (Edge P)]

include bound hl in
theorem integrated (v : ℝ) (he : ∀ t ∈ Ioc (0:ℝ) 1, (∀ e, 0 < l t e) ∧
    ∀ e, theta P (l t) e = 2*π*t) :
    HasSum (fun k => (∑ e, (degree P e : ℝ) * (ell P e)^2 * w k e) / ((k:ℝ)+1))
      (4 * (Fintype.card T * v - energy P (cov (2*v)) (l 1) / 2)) := by
  have hz : l 0 = 0 := by
    ext e
    rw [hl 0 (left_mem_Icc.mpr zero_le_one)]
    simp
  have hb : Branch P l := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      rw [hz]
      exact ⟨le_rfl,fun e => by rw [theta_zero P _ e rfl,mul_zero]⟩
    obtain ⟨hp,ht'⟩ := he t ⟨h,ht.2⟩
    exact ⟨fun e => (hp e).le,ht'⟩
  rw [← integrate P v l hb (branch_cont P w l bound hl) hz,← mul_assoc,Finset.mul_sum]
  simp only [Finset.sum_div]
  exact hasSum_sum fun e _ => single P w l bound hl e

end CFMPA.Series
