import Lean_Code.Proofs.Volume.Coefficient
import Mathlib.Analysis.MeanInequalitiesPow

/-! R2 2222–2258. The nonnegative matrix majorant gives the full
weighted L^p estimate for every real p ≥ k, by Jensen on each row. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global Finset
open scoped Classical

variable {E : Type} [Fintype E] {q Y f : E → ℝ} {k : ℕ} {c : ℝ}

private theorem submean (a b : E → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, a i ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i, a i * b i)^p ≤ ∑ i, a i * (b i)^p := by
  let A : Option E → ℝ := fun i => i.elim (1-∑ j, a j) a
  let B : Option E → ℝ := fun i => i.elim 0 b
  have H := rpow_arith_mean_le_arith_mean_rpow univ A B
    (by rintro (_|i) _; exact sub_nonneg.mpr hs; exact ha i)
    (by simp [Fintype.sum_option,A])
    (by rintro (_|i) _; exact le_rfl; exact hb i) hp
  simpa [Fintype.sum_option,A,B,Real.zero_rpow (by linarith : p ≠ 0)] using H

def weighted (q : E → ℝ) (p : ℝ) (f : E → ℝ) :=
  (∑ e, q e * |f e|^p) ^ (1/p)

theorem Dom.lp (h : Dom q q Y k c f) (hY : ∀ e, 0 ≤ Y e) (hq : ∀ e, 0 ≤ q e)
    {p : ℝ} (hkp : (k:ℝ) ≤ p) (hk : 0 < k) :
    weighted q (p/k) f ≤ c * (weighted q p Y)^k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let r := p/(k:ℝ)
  have hr : 1 ≤ r := (one_le_div hk').mpr hkp
  have hr' : 0 < r := by linarith
  have kr : (k:ℝ) * r = p := mul_div_cancel₀ _ hk'.ne'
  rcases h.1.eq_or_lt with hz|hc
  · have hs : ∀ e, f e = 0 := by
      intro e
      have hh (t) : Y t ≤ ‖Y‖ := by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hY t)] using norm_le_pi_norm Y t
      have H := h.sup hY (norm_nonneg _) hh e
      rw [← hz,zero_mul] at H
      exact abs_nonpos_iff.mp H
    change weighted q r f ≤ _
    simp [weighted,hs,← hz,Real.zero_rpow hr'.ne',Real.zero_rpow (inv_ne_zero hr'.ne')]
  obtain ⟨_,M,hm,hrow,hcol,hdom⟩ := h
  have col (i) : ∑ e, q e * (M e i/c) ≤ q i := by
    simp_rw [← mul_div_assoc,← sum_div]
    exact (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact hcol i)
  have bound (e) : (|f e|/c)^r ≤ ∑ i, (M e i/c) * |Y i|^p := by
    have H := submean (fun i => M e i/c) (fun i => (Y i)^k)
      (fun i => div_nonneg (hm e i) hc.le) (fun i => pow_nonneg (hY i) k)
      (by rw [← sum_div,div_le_one hc]; exact hrow e) hr
    refine le_trans (rpow_le_rpow (y:=∑ i, (M e i/c) * (Y i)^k)
      (div_nonneg (abs_nonneg _) hc.le) ?_ hr'.le) ?_
    · simp_rw [div_mul_eq_mul_div,← sum_div]
      exact div_le_div_of_nonneg_right (hdom e) hc.le
    refine H.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [abs_of_nonneg (hY i),← rpow_natCast_mul (hY i),kr]
  have hs : ∑ e, q e * (|f e|/c)^r ≤ ∑ i, q i * |Y i|^p := by
    apply le_trans (sum_le_sum (s:=univ) fun e _ => mul_le_mul_of_nonneg_left (bound e) (hq e))
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    exact sum_le_sum fun i _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (col i) (by positivity)
  have hn : 0 ≤ ∑ i, q i * |Y i|^p :=
    sum_nonneg fun i _ => mul_nonneg (hq i) (by positivity)
  have ht := rpow_le_rpow
    (sum_nonneg (s:=univ) fun e _ => mul_nonneg (hq e)
      (rpow_nonneg (div_nonneg (abs_nonneg (f e)) hc.le) r)) hs (one_div_pos.mpr hr').le
  simp_rw [Real.div_rpow (abs_nonneg _) hc.le,← mul_div_assoc,← sum_div] at ht
  rw [Real.div_rpow (sum_nonneg fun e _ => mul_nonneg (hq e) (by positivity)) (by positivity),
    ← rpow_mul hc.le,mul_one_div_cancel hr'.ne',rpow_one,div_le_iff₀ hc] at ht
  unfold weighted
  rw [← rpow_mul_natCast hn,show 1/p*k = 1/r by simp [r,div_eq_mul_inv,mul_comm],mul_comm c]
  exact ht

theorem w_lp {T : Type} [Fintype T] {P : Pairing T} [Fintype (Edge P)]
    {ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ}
    {D : ℝ} (hD : 0 < D) (hψ : ∀ i j, ‖ψ i j‖ ≤ D^j)
    {Y : Edge P → ℝ} (hY : ∀ e, 0 ≤ Y e) {p : ℝ} (hk : 0 < k) (hkp : (k:ℝ) ≤ p) :
    weighted (mass P) (p/k) (w P ψ Y k) ≤ b (96*D) k * (weighted (mass P) p Y)^k :=
  (w_dom hD hψ hY k).lp hY (fun e => (deg_pos P e).le) hkp hk

section operators
variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

theorem lift_lp (x : Edge P → ℝ) (p : ℝ) :
    weighted (fun _ => 1) p (fun s : SlotAt T => x (read P s)) = weighted (mass P) p x := by
  unfold weighted
  simp only [one_mul,Fintype.sum_prod_type,occurrences P (fun e => |x e|^p),mass]

theorem mean_lp (u : SlotAt T → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    weighted (mass P) p (mean P u) ≤ weighted (fun _ => 1) p u := by
  have H (e : Edge P) :
      mass P e * |mean P u e|^p ≤ ∑ s ∈ slots P e, |u s|^p := by
    have d := deg_pos P e
    have hs : ∑ _s ∈ slots P e, 1/(degree P e:ℝ) = 1 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_one_div_cancel d.ne'
    have h := rpow_arith_mean_le_arith_mean_rpow (slots P e) (fun _ => 1/(degree P e:ℝ))
      (fun s => |u s|) (fun _ _ => by positivity) hs (fun _ _ => abs_nonneg _) hp
    rw [← mul_sum,← mul_sum,one_div,inv_mul_eq_div,inv_mul_eq_div] at h
    rw [mass,mul_comm,← le_div_iff₀ d]
    refine le_trans (rpow_le_rpow (abs_nonneg _) ?_ (by linarith)) h
    rw [mean,abs_div,abs_of_pos d]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) d.le
  unfold weighted
  refine rpow_le_rpow (sum_nonneg fun e _ => mul_nonneg (deg_pos P e).le (by positivity))
    ((sum_le_sum (s:=univ) fun e _ => H e).trans ?_) (by positivity)
  exact le_of_eq (by simpa [Fintype.sum_prod_type,pull] using
    (sum_slots P (fun _ => 1) (fun s => |u s|^p)).symm)

theorem mean_linf (u : SlotAt T → ℝ) : ‖mean P u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
  rw [Real.norm_eq_abs]
  exact mean_abs_le P (fun i _ => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i)

theorem lift_linf (x : Edge P → ℝ) :
    ‖fun s : SlotAt T => x (read P s)‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s => norm_le_pi_norm x _
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (slots P e).card from degree_pos P e)
  have he : read P s = e := (mem_filter.mp hs).2
  rw [← he]
  exact norm_le_pi_norm (fun s => x (read P s)) s

end operators
end CFMPA.Volume.Series

