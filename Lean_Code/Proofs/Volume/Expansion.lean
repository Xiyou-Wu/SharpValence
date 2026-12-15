import Lean_Code.Proofs.Volume.Trial
import Lean_Code.Proofs.Bridge

/-! R2 Theorem 1.4 for the convex energy normalized by 2 v at zero.
Identification with hyperbolic measure is isolated as a separate input. -/
noncomputable section
namespace CFMPA.Volume
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

theorem sq_total : (∑ t, sq (beta P t)) = 4*π^2 * ∑ e, 1/(degree P e : ℝ) := by
  change (∑ t, ∑ i, (fun e => ell P e ^ 2) (read P (t,i))) = _
  rw [occurrences P (fun e => ell P e ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := deg_pos P e
  unfold ell
  field_simp
  ring

theorem sixth_total : (∑ t, sixth (beta P t)) = (2*π)^6 * ∑ e, 1/(degree P e : ℝ)^5 := by
  change (∑ t, ∑ i, (fun e => ell P e ^ 6) (read P (t,i))) = _
  rw [occurrences P (fun e => ell P e ^ 6), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := deg_pos P e
  unfold ell
  field_simp

theorem poly_total (v : ℝ) : (∑ t, poly v (beta P t)) =
    Fintype.card T * v - π^2 * (∑ e, 1/(degree P e : ℝ)) + ∑ t, Q (beta P t) := by
  unfold poly
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,sq_total,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem first_coefficient (L : Edge P → ℝ) :
    -(1/8)*(∑ e, (degree P e : ℝ) * (L e)^2 * correction P L e) =
      ∑ t, Q (pull P L t) := by
  have he : (∑ t, ∑ i, pull P L t i ^ 2 * lin (pull P L t) i) =
      ∑ e, -(degree P e : ℝ) * (L e)^2 * correction P L e := by
    let w (s : SlotAt T) := lin (pull P L s.1) s.2
    rw [show (∑ t, ∑ i, pull P L t i ^ 2 * lin (pull P L t) i) =
        ∑ t, ∑ i, pull P (fun e => L e ^ 2) t i * w (t,i) from rfl, sum_slots]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hw (s : SlotAt T) (hs : s ∈ slots P e) :
        w s = -(L e)^2/24 - adjacentDiff P L s / 8 := by
      classical
      have hi : read P s = e := (Finset.mem_filter.mp hs).2
      have hj : Slot.perm (Flags.pick s.2) 0 = s.2 := by
        exact (show ∀ i, Slot.perm (Flags.pick i) 0 = i by decide) s.2
      simp only [w,lin,adjacentDiff,localSix,pull,hj,Prod.mk.eta,hi]
      ring
    rw [Finset.sum_congr rfl hw,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.sum_div,correction_eq]
    change (L e)^2 * ((degree P e : ℝ) * _ - _) = _
    have hp := deg_pos P e
    field_simp
    ring
  simp only [lin_sum,← Finset.mul_sum,neg_mul,Finset.sum_neg_distrib] at he
  linarith only [he]

omit [Fintype (Edge P)] in
theorem beta_small {ρ : ℝ} (hr : 0 < ρ) (hd : ∀ e, 2*π/ρ ≤ (degree P e : ℝ)) (t : T) :
    ‖beta P t‖ ≤ ρ := by
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
  change ‖ell P (read P (t,i))‖ ≤ ρ
  rw [Real.norm_eq_abs,abs_of_pos (ell_pos P _),ell,div_le_iff₀ (deg_pos P _),mul_comm ρ]
  exact (div_le_iff₀ hr).mp (hd _)

theorem volume_expansion :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (R : Pairing U) [Fintype (Edge R)],
    (∀ e, M ≤ (degree R e : ℝ)) → ∀ L, Equations R L → ∀ v : ℝ,
      |energy R (cov (2*v)) L / 2 -
        (Fintype.card U * v - π^2 * (∑ e, 1/(degree R e : ℝ)) + ∑ t, Q (beta R t))|
        ≤ C * ∑ e, 1/(degree R e : ℝ)^5 := by
  obtain ⟨ρ,K,hr,hk,h⟩ := trial_estimates
  refine ⟨2*π/ρ,K*(2*π)^6,by positivity,by positivity,?_⟩
  intro U inst R inst' hd L he v
  have htr (t : U) := h v (beta R t) (fun i => ell_pos R _) (beta_small R hr hd t)
  have hlo := Finset.sum_le_sum (s:=Finset.univ) (fun t _ =>
    (htr t).2 (pull R L t) (fun _ => (he.1 _).le))
  have hhi := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => (htr t).1)
  have hm := energy_min R (cov_convex (2*v)) (cov_deriv (2*v)) he.1 he.2
    (ell R) (fun e => (ell_pos R e).le)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,sixth_total,obj_total,poly_total] at hlo
  change (∑ t, obj (cov (2*v)) (beta R t) (pull R (ell R) t)) ≤ _ at hhi
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sixth_total,obj_total,poly_total] at hhi
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi,hm]

end CFMPA.Volume
