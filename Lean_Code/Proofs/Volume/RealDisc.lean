import Lean_Code.Proofs.Volume.ClosedDisc

/-! R2 2258–2262, real specialization on the entire interval [-1,1]
and positivity of the Gram discriminant throughout the input box. -/
noncomputable section
namespace CFMPA.Volume.Series.Disc
open CFMPA.Hessian CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global Set Filter Topology
open scoped Classical

variable {T : Type} [Fintype T] {P : Pairing T} [Fintype (Edge P)] {Y : Edge P → ℝ} {z : ℝ}

def realW (P : Pairing T) (Y : Edge P → ℝ) (z : ℝ) (e : Edge P) :=
  ∑' k, w P ψ Y k e*z^k

theorem realW_complex (P : Pairing T) (Y : Edge P → ℝ) (z : ℝ) (e : Edge P) :
    (realW P Y z e : ℂ) = sumW P Y z e := by
  simp only [realW,sumW,Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_pow]

theorem DiscSolution.real_sums (h : DiscSolution P Y) (hz : |z| ≤ 1) (e) :
    Summable (fun k => |w P ψ Y k e * z^k|) ∧ |realW P Y z e - 1| < 1/2 := by
  have hc : ‖(z:ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hz
  constructor
  · have hs := h.absolute_W z hc e
    simpa [norm_mul,abs_mul,norm_pow,abs_pow,Real.norm_eq_abs] using hs
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,realW_complex]
  exact h.window z hc e

theorem DiscSolution.real_coeffs (h : DiscSolution P Y) (i) (v : Six) (hv : ‖v‖ ≤ 4*‖Y‖) :
    HasSum (fun j => ψ i j (fun _ => v)) (1-H i v) := by
  have hn : ‖(fun k => (v k : ℂ))‖ ≤ 4*‖Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [Complex.norm_real]
    exact (norm_le_pi_norm v k).trans hv
  have ha := (h.absolute_H i _ hn).of_norm.hasSum
  have hh := h.real_extension i v hv
  unfold complexH at hh
  have he (j) := extend_real (ψ i j) (fun _ => v)
  simp_rw [he] at ha hh
  apply Complex.hasSum_ofReal.mp
  rw [Complex.ofReal_sub,Complex.ofReal_one,← hh,sub_sub_cancel]
  exact ha

theorem DiscSolution.real_fixed (h : DiscSolution P Y) (hz : |z| ≤ 1) (e) :
    realW P Y z e * mean P (fun s =>
      H s.2 (pull P (fun a => z*Y a*(realW P Y z a)^2) s.1)) e = 1 := by
  have hc : ‖(z:ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hz
  let v (t : T) := pull P (fun a => z*Y a*(realW P Y z a)^2) t
  have he (t : T) : arg P Y z t = fun k => (v t k : ℂ) := by
    funext k
    simp only [arg,v,pull,Complex.ofReal_mul,Complex.ofReal_pow,realW_complex]
  have hv (t) : ‖v t‖ ≤ 4*‖Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [← Complex.norm_real,← show arg P Y z t k = (v t k : ℂ) from congrFun (he t) k]
    exact (norm_le_pi_norm _ _).trans (h.argument z hc t)
  have hi (s : SlotAt T) : complexH s.2 (arg P Y z s.1) = (H s.2 (v s.1) : ℂ) := by
    rw [he,h.real_extension _ _ (hv s.1)]
  have heq := h.fixed z hc e
  simp_rw [hi] at heq
  apply Complex.ofReal_injective
  simp only [mean,Complex.ofReal_mul,realW_complex,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Complex.ofReal_one]
  exact heq

theorem real_disc :
    ∃ M : ℝ, 0 < M ∧ ∀ {U : Type} [Fintype U] (R : Pairing U) [Fintype (Edge R)],
      (∀ e, M ≤ (degree R e : ℝ)) → DiscSolution R (input R) ∧
        ∀ v : Six, ‖v‖ ≤ 4*‖input R‖ → 0 < Hessian.D v := by
  obtain ⟨B,hB,h⟩ := closed_disc
  have hd : ∀ᶠ v in 𝓝 (0:Six), 0 < Hessian.D v :=
    continuousAt_const.eventually_lt D_smooth.continuousAt (by simp)
  obtain ⟨δ,hδ,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hd
  refine ⟨max B (2*Real.pi/Real.sqrt (δ/4)),hB.trans_le (le_max_left _ _),?_⟩
  intro U inst R inst' hg
  refine ⟨h R (fun e => (le_max_left _ _).trans (hg e)),?_⟩
  have hn : ‖input R‖ ≤ δ/4 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ input R e from sq_nonneg _)]
    have hb : ell R e ≤ Real.sqrt (δ/4) := by
      rw [ell,div_le_iff₀ (deg_pos R e),mul_comm (Real.sqrt _)]
      exact (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans (hg e))
    exact (pow_le_pow_left₀ (ell_pos R e).le hb 2).trans (Real.sq_sqrt (by positivity)).le
  intro v hv
  refine he ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith

end CFMPA.Volume.Series.Disc

