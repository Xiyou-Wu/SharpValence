import Lean_Code.Proofs.Sharp.Obstruction

/-! A strictly positive outward derivative on the boundary of a positive length box
puts a zero of the extended gluing equations in its interior. -/
noncomputable section
namespace CFMPA.B175
open CFMP7 CFMP7.Cell CFMP7.Spec CFMP7.Realization CFMPA.Global Set Real
open scoped Classical

variable {T : Type} [Fintype T] (Q : Pairing T) [Fintype (Edge Q)]

theorem force_zero_iff (L : Edge Q → ℝ) :
    force Q L = 0 ↔ ∀ e, theta Q L e = 2 * π := by
  constructor
  · intro h e
    have H := congrArg (fun f : (Edge Q → ℝ) →L[ℝ] ℝ => f (Pi.single e 1)) h
    change force Q L (Pi.single e 1) = 0 at H
    rw [force_apply, Finset.sum_eq_single e] at H
    · simpa [sub_eq_zero] using H
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · intro h
    ext1 V
    simp [force_apply,h]

theorem near_solution (C : Edge Q → ℝ) (r μ : ℝ) (hr : 0 < r) (hm : 0 < μ)
    (hc : ∀ e, r < C e) (hres : ∑ e, |theta Q C e - 2*π| < μ * r)
    (hH : ∀ e, ∃ t i, read Q (t,i) = e ∧ ∀ x v : Six,
      ‖x - pull Q C t‖ ≤ r → μ*(v i)^2 ≤ J x v v) :
    ∃ L, Equations Q L ∧ ‖L-C‖ < r := by
  have hc' := Metric.mem_closedBall_self (x := C) hr.le
  obtain ⟨L,hL,hmin⟩ := (isCompact_closedBall C r).exists_isMinOn ⟨C,hc'⟩
    (energy_cont Q 0).continuousOn
  have hd : ‖L-C‖ ≤ r := by rwa [Metric.mem_closedBall,dist_eq_norm] at hL
  have hp (e) : 0 < L e := by
    have h := (norm_le_pi_norm (L-C) e).trans hd
    rw [Pi.sub_apply,Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1,hc e]
  have der := energy_deriv Q 0 L hp
  have interior : ‖L-C‖ < r := by
    refine hd.lt_of_ne fun he => ?_
    have ho := Sharp.force_outward_on_sphere Q C r μ hr hm hc hres hH (L-C) he
    rw [add_sub_cancel] at ho
    have hh := hmin.localize.hasFDerivWithinAt_nonneg der.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall C r).segment_subset hL hc'))
    rw [← neg_sub L C, map_neg] at hh
    exact ho.not_ge (neg_nonneg.mp hh)
  have hloc : IsLocalMin (energy Q (cov 0)) L :=
    hmin.isLocalMin (Metric.closedBall_mem_nhds_of_mem (by rwa [Metric.mem_ball,dist_eq_norm]))
  exact ⟨L,⟨hp,(force_zero_iff Q L).mp (hloc.hasFDerivAt_eq_zero der)⟩,interior⟩

end CFMPA.B175
