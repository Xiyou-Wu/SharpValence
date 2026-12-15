import Lean_Code.Proofs.Local.Gap
import Lean_Code.Proofs.Local.Contract

/-! R2 §9. The excess incurred by testing the regular lengths is
quadratic in the distance from the independent solution. -/
noncomputable section
namespace CFMPA.Variance
open CFMPA.Hessian CFMP7 CFMP7.Cell Set Real Filter Topology Metric CFMPA.Global

private theorem angle_lip :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : Six, ‖x‖ ≤ r → ‖y‖ ≤ r →
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → ‖angle x - angle y‖ ≤ 2*‖x-y‖ := by
  obtain ⟨r,d,hr,ha,_,hd⟩ := Local.small_defect
  refine ⟨r,hr,fun x y hx hy hp hq => ?_⟩
  have hh := hd _ _ hx hy
  rw [ha _ hx hp,ha _ hy hq,sub_sub_sub_comm] at hh
  have hs := norm_sub_norm_le (angle x - angle y) (x-y)
  rw [norm_sub_rev (angle x - angle y) (x-y)] at hs
  linarith only [hs,hh,norm_nonneg (x-y)]

private theorem excess {x y : Six} (b : ℝ) (hp : ∀ i, 0 < x i) (hq : ∀ i, 0 < y i)
    (hl : ‖angle x - angle y‖ ≤ 2*‖x-y‖) :
    Volume.obj (cov b) (angle y) x - Volume.obj (cov b) (angle y) y ≤ 6*‖x-y‖^2 := by
  have hh := cov_support b (x := x) (y := y) (fun i => (hp i).le) (fun i => (hq i).le)
  rw [angleForm_apply] at hh
  have he (i) : (x i - y i) * (angle x i - angle y i) ≤ 2*‖x-y‖^2 := by
    have hu : |x i - y i| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
    have hv : |angle x i - angle y i| ≤ 2*‖x-y‖ := (norm_le_pi_norm _ i).trans hl
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  simp only [Volume.obj,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib] at hh hs ⊢
  norm_num at hs
  linarith only [hh,hs]

theorem y_norm (β : Six) : ‖Y β‖ = ‖β‖^2 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs,Y, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm β j) 2
  · have hh : ‖β‖ ≤ √‖Y β‖ := by
      refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
      apply Real.le_sqrt_of_sq_le
      rw [Real.norm_eq_abs,sq_abs]
      exact (le_abs_self _).trans (norm_le_pi_norm (Y β) i)
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

theorem trial_gap :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
    ∀ (v : ℝ) (β : Six), (∀ i, 0 < β i) → ‖β‖ ≤ ρ →
      (∀ i, 0 < plus β i) ∧
      Volume.obj (cov (2*v)) β (plus β) - Volume.obj (cov (2*v)) β (minus β)
      ≤ C * ‖Y β‖ * Volume.D (Y β) := by
  obtain ⟨B,r,hB,hr,hg⟩ := uniform_g
  obtain ⟨s,hs,hreg⟩ := regular_small
  obtain ⟨δ,hδ,hl⟩ := angle_lip
  have ht : Tendsto minus (𝓝 0) (𝓝 0) := by simpa using minus_analytic.continuousAt.tendsto
  have hy : Tendsto Y (𝓝 0) (𝓝 0) := by simpa using Y_cont.tendsto 0
  obtain ⟨ρ,hρ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (minus_solution.and ((ht.eventually (closedBall_mem_nhds _ hδ)).and
      (hy.eventually (closedBall_mem_nhds _ (lt_min hr hs)))))
  refine ⟨24*B^2,ρ,by positivity,hρ,fun v β hp hb => ?_⟩
  have hh (γ : Six) (hγ : ‖γ‖ ≤ ‖β‖) :=
    h (show γ ∈ closedBall (0 : Six) ρ by simpa using hγ.trans hb)
  obtain ⟨he,hx,hy'⟩ := hh β le_rfl
  obtain ⟨hp',ha,-⟩ := he hp
  have hplus (i) : 0 < plus β i :=
    ((hh _ (norm_diag β i)).1 (fun _ => hp i)).1 0
  refine ⟨hplus,?_⟩
  have hmn : ‖minus β‖ ≤ δ := by simpa using hx
  have hpl : ‖plus β‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun i => ?_
    have hm : ‖minus (diag (β i))‖ ≤ δ := by simpa using (hh _ (norm_diag β i)).2.1
    exact (norm_le_pi_norm _ 0).trans hm
  have hev := excess (2*v) hplus hp' (hl _ _ hpl hmn hplus hp')
  rw [ha] at hev
  apply hev.trans
  have hY : ‖Y β‖ ≤ min r s := by simpa using hy'
  have hg' := (hreg _ (le_min_iff.mp hY).2 (fun i => sq_pos_of_pos (hp i))).2.2.2
  let D := Volume.D (Y β)
  have hn : 0 ≤ D := Volume.D_nonneg _
  have hk : ‖plus β - minus β‖ ≤ ‖β‖ * (B * (2 * √D)) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hyi : Y (diag (β i)) = diag (Y β i) := rfl
    have hlip := (hg _ (norm_nonneg _) (le_min_iff.mp hY).1 _ _ le_rfl (norm_diag _ i)).1
    have hu : |g (Y β) i - g (diag (Y β i)) i| ≤ B * (2 * √D) :=
      (norm_le_pi_norm _ i).trans (hlip.trans (mul_le_mul_of_nonneg_left (diag_dist _ _) hB.le))
    change ‖β i * g (Y (diag (β i))) 0 - β i * g (Y β) i‖ ≤ _
    rw [hyi,hg' i 0,← mul_sub,Real.norm_eq_abs,abs_mul,abs_sub_comm]
    exact mul_le_mul (norm_le_pi_norm β i) hu (abs_nonneg _) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk 2)
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq
  rw [y_norm, mul_pow, mul_pow, mul_pow,Real.sq_sqrt hn]
  unfold D
  ring

end CFMPA.Variance
