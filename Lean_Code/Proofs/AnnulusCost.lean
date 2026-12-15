import Lean_Code.Proofs.Quant.Radial

/-! R2 6.3, the annulus inequality with arbitrary numerical parameters.
The arguments use finite subsums and therefore allow infinite disk sets. -/
noncomputable section
namespace CFMPA.Annulus
open CFMPA.Quant Real Finset

theorem le_G {a : ℝ} (ha : a ≤ 1) (b : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    a*h+b*spread h-charge h ≤ G a b := by
  apply le_csSup _ (show benefit a b h ∈ benefit a b '' Set.Ici 0 from ⟨h,hh,rfl⟩)
  refine ⟨log 2 + |b| *(π/2),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have he : x-log 2 ≤ log (cosh x) := by
    rw [← log_exp x,← log_div (exp_pos x).ne' (by norm_num),log_exp,cosh_eq]
    exact log_le_log (by positivity) (by linarith [exp_pos (-x)])
  have hu : b*arctan (sinh x) ≤ |b| *(π/2) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [neg_pi_div_two_lt_arctan (sinh x)],
      (arctan_lt_pi_div_two _).le⟩) (abs_nonneg _)
  unfold benefit
  linarith only [he,hu,mul_le_mul_of_nonneg_right ha (show 0 ≤ x from hx)]

theorem young {w ξ κ : ℝ} (hw : 0 ≤ w) (hc : w ≤ ξ) (hu : ξ < 1)
    (hk : 1 + ξ^2/(6*(1-ξ^2)) ≤ κ) (h : ℝ) :
    w*h-charge h ≤ κ/2*w^2 := by
  have ht := CFMP7.Annulus.radial (t := 2*w) (by linarith) (by linarith) (2*h)
  change _ ≤ 4 * CFMP7.Annulus.f (2*w/2) at ht
  unfold CFMP7.Annulus.B at ht
  rw [show 2*w/2 = w by ring, show 2*h/2 = h by ring] at ht
  have hp : 0 < 6*(1-w^2) := by nlinarith
  have hq : 0 < 6*(1-ξ^2) := by nlinarith
  have hle : w^2/(6*(1-w^2)) ≤ ξ^2/(6*(1-ξ^2)) := by
    rw [div_le_div_iff₀ hp hq]; nlinarith
  have k : 1 + w^2/(6*(1-w^2)) ≤ κ := (add_le_add_right hle _).trans hk
  have k' := mul_le_mul_of_nonneg_right k (sq_nonneg w)
  rw [add_mul,one_mul,div_mul_eq_mul_div,← pow_add] at k'
  unfold charge
  linarith only [ht,k',CFMP7.Annulus.f_upper hw (hc.trans_lt hu)]

variable {α β J : Type} [Fintype J]

theorem cost {q ξ κ A R L Ω : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) (hu : ξ < 1)
    (hk : 1 + ξ^2/(6*(1-ξ^2)) ≤ κ)
    (h m t : J → ℝ) (a b : α → ℝ) (d w : β → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hm : ∀ i, m i ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ ξ)
    (hA : ∀ s : Finset α, ∑ i ∈ s, b i ^ 2 ≤ A)
    (hR : ∀ s : Finset β, ∑ i ∈ s, w i ^ 2 ≤ 2*R)
    (pack : ∀ (s : Finset α) (u : Finset β), (∑ i, charge (h i)) +
      ((∑ i ∈ s, charge (a i)) + ∑ j ∈ u, charge (d j)) ≤ L)
    (disp : q*|Ω| + L ≤ (∑ i, (m i*h i+t i*spread (h i))) +
      2*q*(∑' i, b i*spread (a i)) + ∑' j, w j*d j) :
    q*|Ω| ≤ 2*q^2*A+κ*R+∑ i, G (m i) (t i) := by
  have hκ : 0 ≤ κ := by
    have H : 0 < 1-ξ^2 := by nlinarith
    exact le_trans (by positivity) hk
  have he := sum_le_sum (s := univ) fun i _ => le_G (hm i) (t i) (hh i)
  rw [sum_sub_distrib] at he
  let k := 2*q^2*A+κ*R+L-∑ i, charge (h i)
  suffices z : 2*q*(∑' i, b i*spread (a i)) + (∑' j, w j*d j) ≤ k by
    unfold k at z
    linarith only [z,he,disp]
  rw [← tsum_mul_left,← le_sub_iff_add_le]
  apply Real.tsum_le_of_sum_le
  · intro i
    exact mul_nonneg (by positivity) (mul_nonneg (hb i) (spread_nonneg (ha i)))
  intro s
  rw [← mul_sum,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  apply Real.tsum_le_of_sum_le (fun j => mul_nonneg (hw j).1 (hd j))
  intro u
  have h1 := sum_le_sum (s := s) fun i _ => angular_charge (ha i) q (b i)
  have h2 := sum_le_sum (s := u) fun j _ => young (hw j).1 (hw j).2 hu hk (d j)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at h1
  rw [sum_sub_distrib,← mul_sum] at h2
  unfold k
  linarith only [pack s u,h1,h2,mul_le_mul_of_nonneg_left (hA s) (by positivity : 0 ≤ 2*q^2),
    mul_le_mul_of_nonneg_left (hR u) hκ]

end CFMPA.Annulus
