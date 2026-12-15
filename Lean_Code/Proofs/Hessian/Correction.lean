import Lean_Code.Proofs.Hessian.Taylor

/-! R2 §8: realization of the analytic germ as angle divided by edge length.
Uniformity is local to six-dimensional length space before any slot sum. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Real Set Topology CFMP7 CFMP7.Cell CFMPA.Global

def Y (L : Six) : Six := fun j => (L j)^2

def theta (L : Six) := Gram.angle (cosh (L 0)) (cosh (L 1)) (cosh (L 2))
  (cosh (L 3)) (cosh (L 4)) (cosh (L 5))

@[simp] theorem Y_zero : Y 0 = 0 := by ext; simp [Y]
@[simp] theorem theta_zero : theta 0 = 0 := by
  simpa [theta] using Gram.angle_zero 1 1 1 1 1 le_rfl le_rfl le_rfl le_rfl

theorem Y_cont : Continuous Y := by unfold Y; fun_prop

theorem theta_cont : Continuous theta := by
  unfold theta
  apply Gram.continuous_angle <;> first | exact fun _ => ch_ge _ | simp only [Real.cosh_eq]; fun_prop

theorem sine_factor (L : Six) (hp : 0 < L 0) (hd : 0 < D (Y L)) :
    sin (theta L) = L 0 * S (Y L) := by
  have hh : 0 < Gram.delta (cosh (L 0)) (cosh (L 1)) (cosh (L 2))
      (cosh (L 3)) (cosh (L 4)) (cosh (L 5)) := by
    simpa only [D,Y,C_sq] using hd
  rw [theta, Gram.sin_angle (ch_ge _) (ch_ge _) (ch_ge _) (ch_ge _) (ch_ge _) hh.le,
    ← Real.sinh_sq, sqrt_sq (sh_pos hp).le, S, ← mul_assoc, T, Real.sqrt_div hd.le]
  simp only [D,R,Y,C_sq,U_sq,mul_div_assoc]

theorem ratio_realizes : ∀ᶠ L : Six in 𝓝 0, 0 < L 0 → theta L / L 0 = ratio (Y L) := by
  have ht : Tendsto theta (𝓝 0) (𝓝 0) := by simpa using theta_cont.tendsto 0
  have hY : Tendsto Y (𝓝 0) (𝓝 0) := by simpa using Y_cont.tendsto 0
  have hd : ∀ᶠ y : Six in 𝓝 0, 0 < D y :=
    continuousAt_const.eventually_lt D_smooth.continuousAt (by norm_num)
  filter_upwards [ht.eventually V_sin, hY.eventually hd] with L hv hd'
  intro hp
  rw [sine_factor L hp hd', mul_pow] at hv
  rw [div_eq_iff hp.ne', ← hv, ratio, Y]
  ring

theorem local_expansion :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 < B ∧ ∀ (L : Six) (r : ℝ), 0 < r → r ≤ ρ →
      (∀ i, 0 < L i) → (∀ i, L i ≤ r) → ∀ i,
      let y := fun j => (L (Slot.perm (Flags.pick i) j))^2
      |angle L i / L i - (1 - y 0/24 + (y 5 - (y 1+y 2+y 3+y 4))/8)| ≤ B * r^4 := by
  obtain ⟨B,hB,h⟩ := ratio_taylor
  have hY : Tendsto Y (𝓝 0) (𝓝 0) := by simpa using Y_cont.tendsto 0
  obtain ⟨ρ,hρ,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ratio_realizes.and (hY.eventually h))
  refine ⟨ρ,B,hρ,hB,?_⟩
  intro L r hr hr' hp hL i
  let K : Six := fun j => L (Slot.perm (Flags.pick i) j)
  have hk (j) : 0 < K j := hp _
  have hb (j) : K j ≤ r := hL _
  have h0 : K 0 = L i := congrArg L (base_zero i)
  have hn : ‖K‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr fun j => by
    rw [Real.norm_eq_abs,abs_of_pos (hk j)]
    exact hb j
  have hn' : ‖Y K‖ ≤ r^2 := (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun j => by
    rw [Y,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hk j).le (hb j) _
  have hmem : K ∈ Metric.closedBall (0 : Six) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hn.trans hr'
  obtain ⟨he, ht⟩ := hh hmem
  have hq : |theta K / K 0 - (1 + linear (Y K))| ≤ B * r^4 := by
    rw [he (hk 0)]
    apply ht.trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    exact (pow_le_pow_left₀ (norm_nonneg _) hn' 2).trans_eq (by ring)
  rw [h0] at hq
  simpa only [linear,neg_div,← add_assoc,← sub_eq_add_neg] using hq

end CFMPA.Hessian
