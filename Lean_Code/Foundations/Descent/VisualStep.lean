import Lean_Code.Foundations.Descent.KleinExtension

namespace CFMP7.Descent.Rigidity.Visual
open CFMP7.Spec Filter Topology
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

private def scale (N : ℕ) (X Y : ℝ) : ℝ :=
  (24*((2*(12*(2^(2*N)*X^2)+1))^N * N)^2*(2*(12*(2^(2*N)*X^2)+1)))^N * (2^(2*N)*X^2)^(N-1) * (2*X*(8*Y)^N)^2 + 1

variable {d : H → H → ℝ} {K : Set H} {f : H → H}

/-- Nearby Klein points a controlled distance from the sphere map to
nearby Klein points. The resulting Hölder constant is uniform even
when K is unbounded. -/
private theorem step_bound (hd : Distance d) {N : ℕ} (hn : 0 < N)
    (h : ∀ x ∈ K, ∀ y ∈ K, d x y ≤ N*d (f x) (f y) ∧ d (f x) (f y) ≤ N*d x y)
    {a : H} (ha : a ∈ K) :
    ∃ M : ℝ, 0 < M ∧ M = scale N (a.val 0) ((f a).val 0) ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t →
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
  refine ⟨L+1,by positivity,rfl,?_⟩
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



private theorem eventually_trim (a x : H) (t : ℝ) {N : ℕ} (hn : 0 < N) :
    ∃ k : ℕ, Trim a x (t*(1/2)^k) N := by
  have h : Tendsto (fun k : ℕ => t*(1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul t
  have h' : Tendsto (fun k : ℕ => (t*(1/2:ℝ)^k)^(2*N)*x.val 0^2) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : 2*N ≠ 0)] using (h.pow (2*N)).mul_const (x.val 0^2)
  exact (h'.eventually (eventually_le_nhds (sq_pos_of_pos a.property.2))).exists

variable {a : H} {N : ℕ} {M : ℝ}

private theorem final_step (hk : Convex ℝ (klein '' K)) (ha : a ∈ K) (hn : 0 < N)
    (step : ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t →
      dist (klein x) (klein y) ≤ 4*t^(2*N) →
      t^(2*N)*(x.val 0*y.val 0) ≤ 2^(2*N)*a.val 0^2 →
      dist (klein (f x)) (klein (f y)) ≤ M*t)
    {x : H} (hx : x ∈ K) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    {y : H} (hy : y ∈ K) (ty : Trim a y t N)
    (hxy : dist (klein x) (klein y) ≤ 2*t^(2*N)) :
    dist (klein (f x)) (klein (f y)) ≤ 2*M*t := by
  obtain ⟨k,hk'⟩ := eventually_trim a x t hn
  induction k generalizing y t with
  | zero =>
    simp only [pow_zero,mul_one] at hk'
    have h := step x hx y hy t ht (by linarith [dist_nonneg (x := klein x) (y := klein y)])
      (trim_pair ht (trim_mono ht hk') (trim_mono ht ty))
    linarith [dist_nonneg (x := klein (f x)) (y := klein (f y))]
  | succ k ih =>
    have ht2 : 0 < t/2 := by positivity
    obtain ⟨z,hz,tz,dxz⟩ := retract hk hx ha ht2 (by linarith) N
    have dzy : dist (klein z) (klein y) ≤ 4*t^(2*N) := by
      have hh := dist_triangle (klein z) (klein x) (klein y)
      rw [dist_comm (klein z) (klein x)] at hh
      linarith [pow_le_pow_left₀ ht2.le (by linarith : t/2 ≤ t) (2*N)]
    have h := step z hz y hy t ht dzy (trim_pair ht tz (trim_mono ht ty))
    have hx' : Trim a x (t/2*(1/2)^k) N := by
      rw [show t/2*(1/2:ℝ)^k = t*(1/2:ℝ)^(k+1) by rw [pow_succ];ring]
      exact hk'
    have hh := ih ht2 (by linarith) hz tz dxz hx'
    linarith [dist_triangle (klein (f x)) (klein (f z)) (klein (f y))]

theorem modulus (hd : Distance d) {L : ℝ} (hL : 1 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Set H) (a : H) (f : H → H),
      Convex ℝ (klein '' K) → a ∈ K → a.val 0 = 1 → (f a).val 0 = 1 →
      LipschitzBounds d K f L →
      ∀ x ∈ K, ∀ y ∈ K, dist (klein x) (klein y) < δ →
        dist (klein (f x)) (klein (f y)) < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt L
  have hn : 0 < N := by exact_mod_cast (by linarith : 0 < (N:ℝ))
  let M := scale N 1 1
  have hM : 0 < M := by unfold M scale; positivity
  let t := min 1 (ε/(5*M))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have small : 4*M*t < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 5*M)).mp
      (show t ≤ ε/(5*M) from min_le_right _ _)
    linarith [mul_pos hM ht]
  refine ⟨t^(2*N),by positivity,?_⟩
  intro K a f hk ha a1 f1 bounds
  have b (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      d x y ≤ N*d (f x) (f y) ∧ d (f x) (f y) ≤ N*d x y := by
    obtain ⟨h,h'⟩ := bounds x hx y hy
    exact ⟨h.trans (mul_le_mul_of_nonneg_right hN.le (hd _ _).1),
      h'.trans (mul_le_mul_of_nonneg_right hN.le (hd _ _).1)⟩
  obtain ⟨m,_,he,step⟩ := step_bound hd hn b ha
  rw [a1,f1] at he
  rw [show m = M from he] at step
  intro x hx y hy hxy
  have ht2 : 0 < t/2 := by positivity
  obtain ⟨z,hz,tz,dxz⟩ := retract hk hx ha ht ht' N
  obtain ⟨w,hw,tw,dyw⟩ := retract hk hy ha ht2 (by linarith) N
  have dzw : dist (klein z) (klein w) ≤ 4*t^(2*N) := by
    have h1 := dist_triangle (klein z) (klein x) (klein w)
    rw [dist_comm (klein z) (klein x)] at h1
    have h2 := dist_triangle (klein x) (klein y) (klein w)
    have h3 : 2*(t/2)^(2*N) ≤ t^(2*N) := by
      rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    linarith
  have e1 := final_step hk ha hn step hx ht ht' hz tz dxz
  have e2 := final_step hk ha hn step hy ht2 (by linarith) hw tw dyw
  have e3 := step z hz w hw t ht dzw (trim_pair ht (trim_mono ht tz) tw)
  rw [dist_comm (klein (f y))] at e2
  linarith [dist_triangle (klein (f x)) (klein (f z)) (klein (f y)),
    dist_triangle (klein (f z)) (klein (f w)) (klein (f y))]

end
end CFMP7.Descent.Rigidity.Visual

