import Lean_Code.Foundations.Descent.KleinMetric

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

def Trim (a x : H) (t : ℝ) (N : ℕ) := t^(2*N)*x.val 0^2 ≤ a.val 0^2

private theorem norm_convex (u v : Space) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    sqNorm (δ • u + (1-δ) • v) ≤ δ*sqNorm u + (1-δ)*sqNorm v := by
  unfold sqNorm
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hd')) (sq_nonneg (u i-v i))]

theorem retract {K : Set H} (hk : Convex ℝ (klein '' K)) {x a : H}
    (hx : x ∈ K) (ha : a ∈ K) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (N : ℕ) :
    ∃ z ∈ K, Trim a z t N ∧ dist (klein x) (klein z) ≤ 2*t^(2*N) := by
  let δ := t^(2*N)
  have pd : 0 < δ := by unfold δ; positivity
  have sm : δ ≤ 1 := pow_le_one₀ ht.le ht'
  obtain ⟨z,hz,he⟩ := hk (Set.mem_image_of_mem klein ha) (Set.mem_image_of_mem klein hx)
    pd.le (sub_nonneg.mpr sm) (by ring)
  refine ⟨z,hz,?_,?_⟩
  · have hh := norm_convex (klein a) (klein x) pd.le sm
    rw [← he,norm_klein z,norm_klein a] at hh
    have h : δ / a.val 0^2 ≤ 1/z.val 0^2 := by
      rw [show δ / a.val 0^2 = δ * (1/a.val 0^2) by ring]
      linarith [mul_le_mul_of_nonneg_left (norm_less x).le (sub_nonneg.mpr sm)]
    have pa := a.property.2
    have pz := z.property.2
    field_simp at h
    exact h
  · rw [he,dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    change |klein x i - (δ * klein a i + (1-δ)*klein x i)| ≤ 2*δ
    rw [show klein x i - (δ * klein a i + (1-δ)*klein x i) =
      (klein x i-klein a i)*δ by ring,abs_mul,abs_of_pos pd]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (by linarith [klein_coord x i,klein_coord a i])) pd.le

theorem trim_mono {a x : H} {t : ℝ} {N : ℕ} (ht : 0 < t) (h : Trim a x t N) :
    Trim a x (t/2) N := by
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ t/2) (by linarith : t/2 ≤ t) (2*N))
    (sq_nonneg _)) h

theorem trim_pair {a x y : H} {t : ℝ} {N : ℕ} (ht : 0 < t)
    (hx : Trim a x (t/2) N) (hy : Trim a y (t/2) N) :
    t^(2*N)*(x.val 0*y.val 0) ≤ 2^(2*N)*a.val 0^2 := by
  have h : (t/2)^(2*N)*(x.val 0*y.val 0) ≤ a.val 0^2 := by
    unfold Trim at hx hy
    nlinarith [mul_nonneg (by positivity : 0 ≤ (t/2)^(2*N)) (sq_nonneg (x.val 0-y.val 0))]
  rw [div_pow] at h
  field_simp at h
  linarith

end
end CFMP7.Descent.Rigidity
