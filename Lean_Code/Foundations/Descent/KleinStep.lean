import Lean_Code.Foundations.Descent.KleinDistortion

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

private theorem scale_bound {δ t A B P Q R : ℝ} {N : ℕ}
    (hn : 0 < N) (hd : 0 ≤ δ) (hp : 0 < P) (hq : 0 < Q) (hb : 0 ≤ B)
    (h : t^2 * Q ≤ B * (δ * P)) (hP : δ*P ≤ A) (hQ : P ≤ R * Q^N) :
    t^(2*N) ≤ B^N * A^(N-1) * R * δ := by
  have hp' : 0 ≤ δ*P := by positivity
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ t^2 * Q) h N
  rw [mul_pow,mul_pow,← pow_mul] at h1
  apply le_of_mul_le_mul_right _ (pow_pos hq N)
  refine h1.trans ?_
  have h2 := pow_le_pow_left₀ hp' hP (N-1)
  have he : (δ*P)^N = (δ*P)^(N-1) * (δ*P) := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  rw [he]
  have hA := hp'.trans hP
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h2
    (mul_le_mul_of_nonneg_left hQ hd) hp' (by positivity)) (pow_nonneg hb N)).trans
  exact le_of_eq (by ring)

variable {d : H → H → ℝ} {K : Set H} {f : H → H}

/-- Nearby Klein points a controlled distance from the sphere map to
nearby Klein points. The resulting Hölder constant is uniform even
when K is unbounded. -/
theorem step_bound (hd : Distance d) {N : ℕ} (hn : 0 < N)
    (h : ∀ x ∈ K, ∀ y ∈ K, d x y ≤ N*d (f x) (f y) ∧ d (f x) (f y) ≤ N*d x y)
    {a : H} (ha : a ∈ K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t →
      dist (klein x) (klein y) ≤ 4*t^(2*N) →
      t^(2*N)*(x.val 0*y.val 0) ≤ 2^(2*N)*a.val 0^2 →
      dist (klein (f x)) (klein (f y)) ≤ M*t := by
  let A := 2^(2*N)*a.val 0^2
  let C := 12*A+1
  let B := 24*((2*C)^N * N)^2*(2*C)
  let r := 2*a.val 0*(8*(f a).val 0)^N
  let R := r^2
  have pa := a.property.2
  have pf := (f a).property.2
  have pA : 0 < A := by unfold A; positivity
  have pC : 0 < C := by unfold C; positivity
  have pB : 0 < B := by unfold B; positivity
  have pr : 0 < r := by unfold r; positivity
  have pR : 0 < R := by unfold R; positivity
  let L := B^N * A^(N-1) * R
  have pL : 0 < L := by unfold L; positivity
  refine ⟨L+1,by positivity,?_⟩
  intro x hx y hy t ht hxy hz
  let δ := t^(2*N)
  have hp := mul_pos x.property.2 y.property.2
  have hq := mul_pos (f x).property.2 (f y).property.2
  have hi : Real.cosh (d x y)-1 ≤ 12*(δ*(x.val 0*y.val 0)) := by
    unfold δ
    linarith [klein_upper hd x y,mul_le_mul_of_nonneg_right hxy hp.le]
  have hc : Real.cosh (d x y) ≤ C := by
    unfold C A
    unfold δ at hi
    linarith
  have h1 : dist (klein (f x)) (klein (f y))^2 * ((f x).val 0*(f y).val 0) ≤
      B * (δ*(x.val 0*y.val 0)) := by
    have hh := cosh_dilate (hd _ _).1 (hd _ _).1 (h x hx y hy).2 hc
    have hh' := mul_le_mul_of_nonneg_left hi
      (show 0 ≤ ((2*C)^N * N)^2*(2*C) by positivity)
    unfold B
    linarith [klein_lower hd (f x) (f y)]
  have h2 : x.val 0*y.val 0 ≤ R*((f x).val 0*(f y).val 0)^N := by
    have hx' : x.val 0 ≤ r*((f x).val 0)^N := image_growth hd (h x hx a ha).1
    have hy' : y.val 0 ≤ r*((f y).val 0)^N := image_growth hd (h y hy a ha).1
    rw [mul_pow,show R = r*r by unfold R;ring,mul_mul_mul_comm]
    exact mul_le_mul hx' hy' y.property.2.le (x.property.2.le.trans hx')
  have bd : dist (klein (f x)) (klein (f y))^(2*N) ≤ L*δ :=
    scale_bound hn (by unfold δ; positivity) hp hq pB.le h1 hz h2
  apply le_of_pow_le_pow_left₀ (by omega : 2*N ≠ 0) (by positivity : 0 ≤ (L+1)*t)
  rw [mul_pow]
  exact bd.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by linarith : 1 ≤ L+1) (by omega))) (by positivity))

end
end CFMP7.Descent.Rigidity
