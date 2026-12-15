import Lean_Code.Foundations.Descent.KleinStep
import Lean_Code.Foundations.Descent.KleinRetract

/-! R1 §7. Uniform continuity up to the ideal sphere for a bilipschitz
self-map of a Klein-convex set. The argument uses dyadic contractions
towards any fixed point of the set. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Filter Topology
noncomputable section

private theorem eventually_trim (a x : H) (t : ℝ) {N : ℕ} (hn : 0 < N) :
    ∃ k : ℕ, Trim a x (t*(1/2)^k) N := by
  have h : Tendsto (fun k : ℕ => t*(1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul t
  have h' : Tendsto (fun k : ℕ => (t*(1/2:ℝ)^k)^(2*N)*x.val 0^2) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : 2*N ≠ 0)] using (h.pow (2*N)).mul_const (x.val 0^2)
  exact (h'.eventually (eventually_le_nhds (sq_pos_of_pos a.property.2))).exists

variable {f : H → H} {K : Set H} {a : H} {N : ℕ} {M : ℝ}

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

theorem klein_uniform {d : H → H → ℝ} (hd : Distance d)
    (hk : Convex ℝ (klein '' K)) (ha : a ∈ K) {L : ℝ} (hL : 1 ≤ L)
    (bounds : ∀ x ∈ K, ∀ y ∈ K, d x y ≤ L*d (f x) (f y) ∧ d (f x) (f y) ≤ L*d x y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, dist (klein x) (klein y) < δ →
      dist (klein (f x)) (klein (f y)) < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt L
  have hn : 0 < N := by exact_mod_cast (by linarith : 0 < (N:ℝ))
  have b (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      d x y ≤ N*d (f x) (f y) ∧ d (f x) (f y) ≤ N*d x y := by
    obtain ⟨h,h'⟩ := bounds x hx y hy
    exact ⟨h.trans (mul_le_mul_of_nonneg_right hN.le (hd _ _).1),
      h'.trans (mul_le_mul_of_nonneg_right hN.le (hd _ _).1)⟩
  obtain ⟨M,hM,step⟩ := step_bound hd hn b ha
  let t := min 1 (ε/(5*M))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have small : 4*M*t < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 5*M)).mp
      (show t ≤ ε/(5*M) from min_le_right _ _)
    linarith [mul_pos hM ht]
  refine ⟨t^(2*N),by positivity,?_⟩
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
end CFMP7.Descent.Rigidity
