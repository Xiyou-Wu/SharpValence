import Lean_Code.Proofs.B175.Cert.Table
import Lean_Code.Proofs.Global.Gradient

/-! Propagation of the checked local angle errors. No branch or degree
formula is assumed for the angular sums on the base table. -/
noncomputable section
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175 CFMP7 CFMP7.Spec CFMPA.Global
open Real

def valAngle (t : Base) (i : Fin 6) := angle (fun j => CFMPA.B175.C0 (proj t j)) i

theorem slot_bound (t : Base) (i : Fin 6) (h : slotOK t i = true) :
    |valAngle t i * 100000000000000000000 - (q t i : ℝ)| ≤ 3 := by
  let v := inputs t i
  have H := node_sound (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (q t i) h
  simp only [v,inputs,coord,Int.cast_natCast] at H
  simp only [valAngle,angle,CFMPA.B175.cosh_C0]
  exact H

theorem all_bound (h : RangeOK rowOK 0 175) (t : Base) (i : Fin 6) :
    |valAngle t i * 100000000000000000000 - (q t i : ℝ)| ≤ 3 := by
  apply slot_bound
  have H := h t.val (Nat.zero_le _) t.isLt
  simp only [rowOK,Nat.mod_eq_of_lt t.isLt,Fin.eta,Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := H
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem acc_eq (u : Label) (m : ℕ) :
    acc u m = ∑ n : Fin m, q (pickNat u n.val).1 (pickNat u n.val).2 := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    rw [acc,ih,Fin.sum_univ_castSucc]
    rfl

theorem sum_bounds (h : RangeOK sumOK 0 147) (u : Label) :
    deg u ≤ 83 ∧ 628318530717958647640 ≤ acc u (deg u) ∧
      acc u (deg u) ≤ 628318530717958647730 := by
  have H := h u.val (Nat.zero_le _) u.isLt
  simpa only [sumOK,Nat.mod_eq_of_lt u.isLt,Fin.eta,decide_eq_true_eq] using H

theorem from_scaled {z : ℝ} {a : ℕ}
    (h : |z * 100000000000000000000 - (a:ℝ)| ≤ 249)
    (lo : 628318530717958647640 ≤ a) (hi : a ≤ 628318530717958647730) :
    |z - 2*π| ≤ 4/10^18 := by
  have l : (628318530717958647640:ℝ) ≤ a := by exact_mod_cast lo
  have r : (a:ℝ) ≤ 628318530717958647730 := by exact_mod_cast hi
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [hl,l,pi_lt_d20],by linarith only [hu,r,pi_gt_d20]⟩

theorem residual_base (rows : RangeOK rowOK 0 175) (sums : RangeOK sumOK 0 147) (u : Label) :
    |(∑ j : Fin (deg u), valAngle (pick u j).1 (pick u j).2) - 2*π| ≤ 4/10^18 := by
  obtain ⟨hd,lo,hi⟩ := sum_bounds sums u
  refine from_scaled ?_ lo hi
  rw [acc_eq,Nat.cast_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin (deg u), |valAngle (pick u j).1 (pick u j).2 * 100000000000000000000 -
        (q (pick u j).1 (pick u j).2:ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (deg u), (3:ℝ) := Finset.sum_le_sum (fun _ _ => all_bound rows _ _)
    _ ≤ 249 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact_mod_cast (show deg u * 3 ≤ 249 by omega)

variable (P : Realization.Pairing (Fin 175)) (weightId : Edge P → Label)
    (weight_read : ∀ t i, weightId (read P (t,i)) = proj (drop t) i)
    (sum_rule : ∀ (e : Edge P) (V : Base → Fin 6 → ℝ),
      (∑ s ∈ slots P e, V (drop s.1) s.2) =
      ∑ n : Fin (deg (weightId e)), V (pick (weightId e) n).1 (pick (weightId e) n).2)

include weight_read sum_rule in
theorem residual_edge (rows : RangeOK rowOK 0 175) (sums : RangeOK sumOK 0 147) (e : Edge P) :
    |theta P (CFMPA.B175.C0 ∘ weightId) e - 2*π| ≤ 4/10^18 := by
  have V (t : Fin 175) (i : Fin 6) :
      dihedral P (Real.cosh ∘ CFMPA.B175.C0 ∘ weightId) (t,i) = valAngle (drop t) i := by
    simp only [dihedral,localSix,Function.comp_apply,weight_read,valAngle,angle]
  have H := residual_base rows sums (weightId e)
  rw [← sum_rule e valAngle] at H
  simpa only [theta,← V,Prod.mk.eta] using H

variable [Fintype (Edge P)]

theorem card_bound (h : ∀ e, 6 ≤ degree P e) : Fintype.card (Edge P) ≤ 175 := by
  classical
  have H : (∑ e : Edge P, degree P e) = 175 * 6 := by
    have H := Finset.sum_fiberwise (Finset.univ : Finset (SlotAt (Fin 175))) (read P) (fun _ => (1:ℕ))
    simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin] at H
    exact H
  have K : (∑ _e : Edge P, (6:ℕ)) ≤ ∑ e : Edge P, degree P e :=
    Finset.sum_le_sum (fun e _ => h e)
  rw [H,Finset.sum_const,Finset.card_univ,smul_eq_mul] at K
  omega

include weight_read sum_rule in
theorem total (rows : RangeOK rowOK 0 175) (sums : RangeOK sumOK 0 147)
    (h : ∀ e, 6 ≤ degree P e) :
    (∑ e, |theta P (CFMPA.B175.C0 ∘ weightId) e - 2*π|) < 1/10^14 := by
  have k : (Fintype.card (Edge P) : ℝ) ≤ 175 := by exact_mod_cast card_bound P h
  calc
    _ ≤ ∑ _e : Edge P, (4:ℝ)/10^18 := Finset.sum_le_sum fun e _ =>
      residual_edge P weightId weight_read sum_rule rows sums e
    _ < _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      linarith only [k]

end CFMPA.B175.Cert
