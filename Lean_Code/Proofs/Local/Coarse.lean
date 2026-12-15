import Lean_Code.Proofs.Local.WallIso

/-! R2 §12. Coarse two-sided hyperbolic distortion suffices for
the Klein compactification. Small-scale Lipschitz regularity is not
assumed. We compare points near infinity, at a scale where the
product of their time coordinates absorbs the additive error. -/
noncomputable section
namespace CFMPA.Coarse
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity CFMP7.Descent.Rigidity.Visual Real Filter Topology
variable {K : Set H} {f : H → H} {N : ℕ}

def Bounds (K : Set H) (f : H → H) (N : ℕ) :=
  ∀ x ∈ K, ∀ y ∈ K, hypDist x y ≤ N * (hypDist (f x) (f y) + 1) ∧
    hypDist (f x) (f y) ≤ N * (hypDist x y + 1)

theorem inflate {u v : ℝ} (_hu : 0 ≤ u) (hv : 0 ≤ v) (h : v ≤ N * (u + 1)) :
    cosh v ≤ (2 * exp 1 * cosh u)^N := by
  have hh : cosh v ≤ exp v := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (by linarith : -v ≤ v)]
  apply hh.trans
  have he := exp_le_exp.mpr h
  rw [exp_nat_mul,exp_add] at he
  apply he.trans
  apply pow_le_pow_left₀ (by positivity)
  have he' : exp u ≤ 2 * cosh u := by rw [cosh_eq]; linarith [exp_pos (-u)]
  exact (mul_le_mul_of_nonneg_right he' (exp_pos _).le).trans_eq (by ring)

theorem grow {x a : H} (h : hypDist x a ≤ N * (hypDist (f x) (f a) + 1)) :
    x.val 0 ≤ (2*a.val 0*(8*exp 1*(f a).val 0)^N) * ((f x).val 0)^N := by
  have H := inflate (hyp_distance _ _).1 (hyp_distance _ _).1 h
  have H' := (cheight (f x) (f a)).2
  have hc : C x a ≤ (8 * exp 1 * (f a).val 0 * (f x).val 0)^N := by
    apply H.trans
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact (mul_le_mul_of_nonneg_left H' (by positivity : 0 ≤ 2*exp 1)).trans_eq (by ring)
  rw [mul_pow] at hc
  rw [mul_assoc (2*a.val 0)]
  exact (cheight x a).1.trans (mul_le_mul_of_nonneg_left hc
    (by have := a.property.2; positivity))

theorem time_close {x y : H} {δ : ℝ} (high : 1 ≤ δ*x.val 0^2)
    (near : dist (klein x) (klein y) ≤ 3*δ) : 1 ≤ 19*δ*y.val 0^2 := by
  have h : sqNorm (klein x) - sqNorm (klein y) ≤ 6*dist (klein x) (klein y) := by
    unfold sqNorm
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    have h' (j : Fin 3) : klein x j^2 - klein y j^2 ≤ 2 * dist (klein x) (klein y) := by
      apply (le_abs_self _).trans
      rw [sq_sub_sq,abs_mul]
      have h := dist_le_pi_dist (klein x) (klein y) j
      rw [Real.dist_eq] at h
      have h' : |klein x j + klein y j| ≤ 2 := (abs_add_le _ _).trans
        (by linarith [klein_coord x j,klein_coord y j])
      exact mul_le_mul h' h (abs_nonneg _) (by norm_num)
    linarith [h' 0,h' 1,h' 2]
  rw [norm_klein,norm_klein] at h
  have hx : 1/x.val 0^2 ≤ δ := (div_le_iff₀ (sq_pos_of_pos x.property.2)).mpr high
  exact (div_le_iff₀ (sq_pos_of_pos y.property.2)).mp (by linarith)

theorem step_bound (hn : 0 < N) (hb : Bounds K f N) {a : H} (ha : a ∈ K) :
    let A := 2^(2*N)*a.val 0^2
    let B := 2 * (2 * exp 1 * (12*A+1))^N
    let D := 2*a.val 0*(8*exp 1*(f a).val 0)^N
    let M := B^N * D^2 * 19 + 1
    ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t →
      dist (klein x) (klein y) ≤ 4*t^(2*N) →
      t^(2*N)*(x.val 0*y.val 0) ≤ A →
      1 ≤ 19*t^(2*N)*x.val 0^2 → 1 ≤ 19*t^(2*N)*y.val 0^2 →
      dist (klein (f x)) (klein (f y)) ≤ M*t := by
  intro A B D M x hx y hy t ht hxy hz h₁ h₂
  let δ := t^(2*N)
  have hp := mul_pos x.property.2 y.property.2
  have hq := mul_pos (f x).property.2 (f y).property.2
  have pa := a.property.2
  have pb := (f a).property.2
  have pd : 0 < D := by unfold D; positivity
  have pB : 0 < B := by unfold B A; positivity
  have hc : cosh (hypDist x y) ≤ 12*A+1 := by
    linarith only [hz,klein_upper hyp_distance x y,mul_le_mul_of_nonneg_right hxy hp.le]
  have h₃ : dist (klein (f x)) (klein (f y))^2 * ((f x).val 0*(f y).val 0) ≤ B := by
    have hh := inflate (hyp_distance _ _).1 (hyp_distance _ _).1 (hb x hx y hy).2
    have hu := hh.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*exp 1)) N)
    unfold B
    linarith only [hu,klein_lower hyp_distance (f x) (f y)]
  have h₄ : x.val 0*y.val 0 ≤ D^2*((f x).val 0*(f y).val 0)^N := by
    have he := grow (f := f) (hb x hx a ha).1
    have hf := grow (f := f) (hb y hy a ha).1
    rw [mul_pow ((f x).val 0),pow_two D,mul_mul_mul_comm]
    exact mul_le_mul he hf y.property.2.le (x.property.2.le.trans he)
  have lo : 1 ≤ 19*δ*(x.val 0*y.val 0) := by
    have H := mul_le_mul h₁ h₂ zero_le_one (zero_le_one.trans h₁)
    change 1 ≤ 19*t^(2*N)*(x.val 0*y.val 0)
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hp.le)
    linarith only [H]
  have bd : dist (klein (f x)) (klein (f y))^(2*N) ≤ (B^N * D^2 * 19)*δ := by
    have H := pow_le_pow_left₀ (by positivity) h₃ N
    rw [mul_pow,← pow_mul] at H
    have hl := lo.trans (mul_le_mul_of_nonneg_left h₄ (by unfold δ; positivity))
    have hh := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ dist (klein (f x)) (klein (f y))^(2*N) by positivity)
    have h' := mul_le_mul_of_nonneg_right H (show 0 ≤ 19*δ*D^2 by unfold δ; positivity)
    linarith only [hh,h']
  have hm : 1 ≤ M := by unfold M; exact le_add_of_nonneg_left (by positivity)
  apply le_of_pow_le_pow_left₀ (by omega : 2*N ≠ 0) (mul_nonneg (zero_le_one.trans hm) ht.le)
  rw [mul_pow]
  exact bd.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ hm (by omega))) (by positivity))

end CFMPA.Coarse
