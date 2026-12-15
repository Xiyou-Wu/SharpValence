import Lean_Code.Proofs.Volume.Disagreement

/-! Uniform quadratic control of the Lipschitz constant of angle-id
on small cubes. This controls the error proportionally to disagreement. -/
noncomputable section
namespace CFMPA.Volume
open Real Set Filter Topology CFMPA.Global CFMPA.Hessian

private theorem Y_size {x : Six} {r : ℝ} (hx : ‖x‖ ≤ r) : ‖Y x‖ ≤ r^2 := by
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun i => ?_
  rw [Y,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx) 2

private theorem Y_lip {x y : Six} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖Y x - Y y‖ ≤ 2*r*‖x-y‖ := by
  have hr := (norm_nonneg _).trans hx
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h₁ : |x i| ≤ r := (norm_le_pi_norm x i).trans hx
  have h₂ : |y i| ≤ r := (norm_le_pi_norm y i).trans hy
  have h₃ : |x i-y i| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
  have h₄ : |x i+y i| ≤ 2*r := (abs_add_le _ _).trans (by linarith)
  rw [Pi.sub_apply,Y,Y,Real.norm_eq_abs,show x i ^ 2 - y i ^ 2 = (x i+y i)*(x i-y i) by ring,abs_mul]
  exact mul_le_mul h₄ h₃ (abs_nonneg _) (by positivity)

theorem defect_lip : ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
    ∀ r : ℝ, r ≤ ρ → ∀ x y : Six, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    ‖x‖ ≤ r → ‖y‖ ≤ r → ∀ i,
    |angle y i - angle x i - (y i-x i)| ≤ K*r^2*‖y-x‖ := by
  let f : Six → Six := fun w i => H i w
  have hf : ContDiffAt ℝ 1 f 0 := contDiffAt_pi.mpr fun i =>
    (H_analytic i).contDiffAt
  obtain ⟨K,s,hs,hK⟩ := hf.exists_lipschitzOnWith
  have hY : Tendsto Y (𝓝 0) (𝓝 0) := by simpa using Y_cont.tendsto 0
  obtain ⟨ρ,hρ,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hY hs) H_realizes)
  refine ⟨ρ,3*K+1,hρ,by positivity,?_⟩
  intro r hr x y hp hq hx hy i
  have hx' := hh (show x ∈ Metric.closedBall 0 ρ by simpa using hx.trans hr)
  have hy' := hh (show y ∈ Metric.closedBall 0 ρ by simpa using hy.trans hr)
  have hr₀ := (norm_nonneg _).trans hx
  have hs₀ : (0 : Six) ∈ s := mem_of_mem_nhds hs
  have h₁ : |H i (Y x)-1| ≤ K*r^2 := by
    have hu := hK.dist_le_mul _ hx'.1 _ hs₀
    rw [dist_eq_norm,dist_zero_right] at hu
    have hv := (norm_le_pi_norm (f (Y x) - f 0) i).trans
      (hu.trans (mul_le_mul_of_nonneg_left (Y_size hx) K.coe_nonneg))
    simpa [f] using hv
  have h₂ : |H i (Y y)-H i (Y x)| ≤ K*(2*r*‖y-x‖) := by
    have hu := hK.dist_le_mul _ hy'.1 _ hx'.1
    rw [dist_eq_norm,dist_eq_norm] at hu
    exact (norm_le_pi_norm (f (Y y) - f (Y x)) i).trans
      (hu.trans (mul_le_mul_of_nonneg_left (Y_lip hy hx) K.coe_nonneg))
  have h₃ : |y i-x i| ≤ ‖y-x‖ := norm_le_pi_norm (y-x) i
  have h₄ : |y i| ≤ r := (norm_le_pi_norm y i).trans hy
  rw [hy'.2 hq i,hx'.2 hp i,show y i * H i (Y y) - x i * H i (Y x) - (y i - x i) =
    (y i-x i)*(H i (Y x)-1)+y i*(H i (Y y)-H i (Y x)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₃ h₁ (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul h₄ h₂ (abs_nonneg _) hr₀)).trans (by
      linarith only [show 0 ≤ r^2*‖y-x‖ by positivity])

end CFMPA.Volume
