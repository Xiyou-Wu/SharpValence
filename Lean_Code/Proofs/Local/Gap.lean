import Lean_Code.Proofs.Local.Variation

/-! R2 vol:variance, lower trial. The deviation variable is the distance
to a diagonal point, so the estimate remains uniform even near D = 0. -/
noncomputable section
namespace CFMPA.Variance
open CFMPA.Hessian CFMP7 CFMP7.Cell Set Real Filter Topology Metric

theorem norm_diag (y : Six) (i : Fin 6) : ‖diag (y i)‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm y i

theorem gap_bound :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
    ∀ (v : ℝ) (y : Six), (∀ i, 0 < y i) → ‖y‖ ≤ ρ →
      |gap v y - Volume.D y / 64| ≤ C * ‖y‖ * Volume.D y := by
  obtain ⟨B,r,hB,hr,hg⟩ := uniform_g
  obtain ⟨s,hs,hreg⟩ := regular_small
  refine ⟨6*B,min r s,by positivity,by positivity,?_⟩
  intro v y hp hy
  let a := y 0
  let q := y - diag a
  let p := fun t : ℝ => diag a + t • q
  let D := Volume.D y
  have hn : 0 ≤ D := Volume.D_nonneg _
  have hq : ‖q‖ ≤ 2*√D := diag_dist _ _
  have hL (t : ℝ) : HasDerivAt p q t := by
    simpa [p] using ((hasDerivAt_id' t).smul_const q).const_add (diag a)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i) :
      0 < p t i ∧ p t i ≤ ‖y‖ := by
    have hu (j) : y j ≤ ‖y‖ := (le_abs_self _).trans (norm_le_pi_norm y _)
    change 0 < y 0 + t*(y i-y 0) ∧ y 0 + t*(y i-y 0) ≤ ‖y‖
    have h₁ := mul_le_mul_of_nonneg_left (hu i) ht.1
    have h₂ := mul_le_mul_of_nonneg_left (hu 0) (sub_nonneg.mpr ht.2)
    rcases ht.1.eq_or_lt with h|h
    · simpa [← h] using And.intro (hp 0) (hu 0)
    constructor
    · nlinarith only [mul_pos h (hp i),mul_nonneg (sub_nonneg.mpr ht.2) (hp 0).le]
    · linarith only [h₁,h₂]
  have hnorm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖p t‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs,abs_of_pos (he t ht i).1]
      exact (he t ht i).2
  let f := fun t : ℝ => gap v (p t) - t^2 * D / 64
  let f' := fun t : ℝ => -(∑ i, q i * (g (p t) i - g (diag (p t i)) i))/4 - t*D/32
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (f' t) t := by
    have hr' := (hnorm t ht).trans (le_min_iff.mp hy).2
    have hu := d_gap v (hL t) (fun i => (he t ht i).1)
      (hreg _ hr' (fun i => (he t ht i).1))
      (fun i => hreg _ ((norm_diag _ _).trans hr') (fun _ => (he t ht i).1))
    have hj : HasDerivAt (fun t : ℝ => t^2 * D / 64) (t*D/32) t := by
      convert (((hasDerivAt_id' t).pow 2).mul_const D).div_const 64 using 1
      norm_num
      ring
    exact hu.sub hj
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => hd t (Ioo_subset_Icc_self h))
  have hs₁ := hnorm t (Ioo_subset_Icc_self ht)
  let err := fun i => g (p t) i - g (diag (p t i)) i +
      linear (reorder i (p t - diag (p t i)))
  have hb (i) : |q i * err i| ≤ 4 * B * ‖y‖ * D := by
    have hh := (hg ‖y‖ (norm_nonneg _) (le_min_iff.mp hy).1 _ _ hs₁
      ((norm_diag _ i).trans hs₁)).2
    have he' : ‖p t - diag (p t i)‖ ≤ 2*√D := by
      have hh' : p t - diag (p t i) = t • (y - diag (y i)) := by
        ext j
        simp only [p,q,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diag]
        ring
      rw [hh',norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans (diag_dist y i)
    have h₁ := (norm_le_pi_norm _ i).trans (hh.trans
      (mul_le_mul_of_nonneg_left he' (by positivity)))
    simp only [Pi.sub_apply,Real.norm_eq_abs,g_deriv,sub_neg_eq_add] at h₁
    have h₂ : |q i| ≤ 2*√D := (norm_le_pi_norm q i).trans hq
    rw [abs_mul]
    apply (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)).trans_eq
    rw [show 2*√D * (B*‖y‖*(2*√D)) = 4*B*‖y‖*(√D)^2 by ring,Real.sq_sqrt hn]
  have hsum : |∑ i, q i * err i| ≤ 24 * B * ‖y‖ * D := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _ => hb i)).trans_eq
    simp
    ring
  have hmain : f' t = -(∑ i, q i * err i)/4 := by
    have hh : (∑ i, q i * linear (reorder i (p t - diag (p t i)))) = t * D / 8 :=
      d_identity y a t
    simp only [err,mul_add,Finset.sum_add_distrib,hh,f']
    ring
  rw [hmain] at ht'
  have hg0 : gap v (diag a) = 0 := by
    unfold gap
    simp [diag]
  have h0 : p 0 = diag a := by simp [p]
  have h1 : p 1 = y := by simp [p,q]
  simp only [f,h0,h1,hg0,one_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_mul,one_mul,zero_div,sub_zero,div_one] at ht'
  rw [← ht',abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  unfold D at *
  linarith only [hsum]

end CFMPA.Variance
