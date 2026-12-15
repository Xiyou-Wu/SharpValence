import Lean_Code.Proofs.Local.Coarse

/-! R2 §12. Coarse variant of CFMP7.Descent.VisualStep. Uniform
control near the sphere, independent of the chosen base point once
both models are recentered. -/
noncomputable section
namespace CFMPA.Coarse
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity CFMP7.Descent.Rigidity.Visual Real Filter Topology
variable {K : Set H} {f : H → H} {N : ℕ}

def factor (N : ℕ) (u v : ℝ) :=
  let A := 2^(2*N)*u^2
  let B := 2 * (2 * exp 1 * (12*A+1))^N
  let D := 2*u*(8*exp 1*v)^N
  B^N * D^2 * 19 + 1

theorem factor_pos (N : ℕ) (u v : ℝ) : 0 < factor N u v := by
  unfold factor; dsimp; positivity

private theorem eventually_trim (a x : H) (t : ℝ) {N : ℕ} (hn : 0 < N) :
    ∃ k : ℕ, Trim a x (t*(1/2)^k) N := by
  have h : Tendsto (fun k : ℕ => t*(1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul t
  have h' : Tendsto (fun k : ℕ => (t*(1/2:ℝ)^k)^(2*N)*x.val 0^2) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : 2*N ≠ 0)] using (h.pow (2*N)).mul_const (x.val 0^2)
  exact (h'.eventually (eventually_le_nhds (sq_pos_of_pos a.property.2))).exists

theorem descend (hn : 0 < N) (hb : Bounds K f N) {a : H} (ha : a ∈ K)
    (hk : Convex ℝ (klein '' K)) {x : H} (hx : x ∈ K)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    let M := factor N (a.val 0) ((f a).val 0)
    ∃ z ∈ K, Trim a z t N ∧ dist (klein x) (klein z) ≤ 2*t^(2*N) ∧
      dist (klein (f x)) (klein (f z)) ≤ 2*M*t := by
  intro M
  have pm : 0 < M := factor_pos _ _ _
  obtain ⟨k,hk'⟩ := eventually_trim a x t hn
  induction k generalizing t with
  | zero =>
    simp only [pow_zero,mul_one] at hk'
    exact ⟨x,hx,hk',by rw [dist_self]; positivity,by rw [dist_self]; positivity⟩
  | succ k ih =>
    by_cases tx : Trim a x t N
    · exact ⟨x,hx,tx,by rw [dist_self]; positivity,by rw [dist_self]; positivity⟩
    have high : 1 ≤ t^(2*N)*x.val 0^2 :=
      (one_le_pow₀ (ht_one a)).trans (le_of_not_ge tx)
    have ht2 : 0 < t/2 := by positivity
    obtain ⟨z,hz,tz,dxz⟩ := retract hk hx ha ht ht' N
    have hx' : Trim a x (t/2*(1/2)^k) N := by
      rw [show t/2*(1/2:ℝ)^k = t*(1/2:ℝ)^(k+1) by rw [pow_succ];ring]
      exact hk'
    obtain ⟨w,hw,tw,dxw,dw⟩ := ih ht2 (by linarith) hx'
    have low := pow_le_pow_left₀ ht2.le (by linarith : t/2 ≤ t) (2*N)
    have near : dist (klein w) (klein z) ≤ 4*t^(2*N) := by
      linarith [dist_triangle_left (klein w) (klein z) (klein x)]
    have d : dist (klein (f w)) (klein (f z)) ≤ M*t :=
      step_bound hn hb ha w hw z hz t ht near (trim_pair ht tw (trim_mono ht tz))
        (time_close high (by linarith [pow_pos ht (2*N)]))
        (time_close high (by linarith [pow_pos ht (2*N)]))
    exact ⟨z,hz,tz,dxz,by linarith [dist_triangle (klein (f x)) (klein (f w)) (klein (f z))]⟩

theorem high_modulus (hn : 0 < N) (hb : Bounds K f N) {a : H} (ha : a ∈ K)
    (hk : Convex ℝ (klein '' K)) {x y : H} (hx : x ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (high : 1 ≤ t^(2*N)*x.val 0^2)
    (close : dist (klein x) (klein y) ≤ t^(2*N)) :
    dist (klein (f x)) (klein (f y)) ≤ 5*factor N (a.val 0) ((f a).val 0)*t := by
  let M := factor N (a.val 0) ((f a).val 0)
  have ht2 : 0 < t/2 := by positivity
  obtain ⟨z,hz,tz,dxz,dz⟩ := descend hn hb ha hk hx ht ht'
  obtain ⟨w,hw,tw,dyw,dw⟩ := descend hn hb ha hk hy ht2 (by linarith)
  have low : 2*(t/2)^(2*N) ≤ t^(2*N) := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  have near : dist (klein z) (klein w) ≤ 4*t^(2*N) := by
    have h := dist_triangle (klein z) (klein x) (klein w)
    rw [dist_comm (klein z) (klein x)] at h
    linarith [dist_triangle (klein x) (klein y) (klein w)]
  have d : dist (klein (f z)) (klein (f w)) ≤ M*t :=
    step_bound hn hb ha z hz w hw t ht near (trim_pair ht (trim_mono ht tz) tw)
      (time_close high (by linarith [pow_pos ht (2*N)]))
      (time_close high (by linarith [pow_pos ht (2*N),dist_triangle (klein x) (klein y) (klein w)]))
  unfold M at d
  rw [dist_comm (klein (f y))] at dw
  linarith only [dz,d,dw,dist_triangle (klein (f x)) (klein (f z)) (klein (f y)),
    dist_triangle (klein (f z)) (klein (f w)) (klein (f y)),dist_nonneg (x := klein (f z)) (y := klein (f w))]

theorem modulus (hn : 0 < N) (u v : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Set H) (a : H) (f : H → H),
      Convex ℝ (klein '' K) → a ∈ K → a.val 0 = u → (f a).val 0 = v →
      Bounds K f N → ∀ x ∈ K, ∀ y ∈ K, 1 ≤ δ*x.val 0^2 →
      dist (klein x) (klein y) < δ → dist (klein (f x)) (klein (f y)) < ε := by
  let M := factor N u v
  have hM : 0 < M := factor_pos _ _ _
  let t := min 1 (ε/(6*M))
  have ht : 0 < t := by unfold t; positivity
  have small : 5*M*t < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 6*M)).mp
      (show t ≤ ε/(6*M) from min_le_right _ _)
    linarith [mul_pos hM ht]
  refine ⟨t^(2*N),by positivity,?_⟩
  intro K a f hk ha a1 f1 bounds x hx y hy high close
  have h := high_modulus hn bounds ha hk hx hy ht (min_le_left _ _) high close.le
  rw [a1,f1] at h
  exact h.trans_lt small

end CFMPA.Coarse
