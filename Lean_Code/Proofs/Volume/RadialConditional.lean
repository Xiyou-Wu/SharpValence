import Lean_Code.Proofs.Volume.RadialBase

/-! R2 1903–1910. Condition the flow on one initial spoke and average.
All changes in the order of summation are justified by square budgets. -/
noncomputable section
namespace CFMPA.LengthBudget.Double
open CFMPA.Cover CFMPA.Quant.Axis CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open Finset
open scoped Classical
attribute [local instance] Flow.finite
variable {W : Type} {F : Flow W} {d : ℕ} (r : Double F d)

include r in
theorem dpos : 0 < (d:ℝ) := by
  have := r.hd
  exact_mod_cast (show 0 < d by omega)

def seed (s : Bool) (i : Fin d) (x : F.X 0) : ℝ :=
  if r.e x = (s,i) then 1 else 0

def conditional (s : Bool) (i : Fin d) := F.stream 0 (r.seed s i)

theorem cond_good (s i) : F.Good (r.conditional s i) 0 :=
  Flow.stream_good (fun x => by unfold seed; split <;> simp)

theorem cond_one (s i) : (∑ x, r.conditional s i 0 x) = 1 := by
  rw [conditional,Flow.stream_init]
  simp [seed,← Equiv.eq_symm_apply]

theorem cond_init (s i) (x : F.X 0) (h : 0 < r.conditional s i 0 x) :
    F.src 0 x = r.pole s ∧ F.dst 0 x = r.terminal i := by
  rw [conditional,Flow.stream_init,seed] at h
  split at h
  next e => rw [r.src,r.dst,e]; exact ⟨rfl,rfl⟩
  exact (lt_irrefl _ h).elim

theorem mean_mass (s : Bool) (m) (y : F.X m) :
    (1/(d:ℝ)) * (∑ i, r.conditional s i m y) = r.w s m y := by
  induction m with
  | zero =>
    simp only [conditional,Flow.stream_init,seed,r.init,Prod.ext_iff]
    by_cases h : (r.e y).1 = s <;> simp [h]
  | succ m ih =>
    simp_rw [fun i => (r.cond_good s i).2.2 m (Nat.zero_le _) y]
    rw [← sum_mul,← mul_assoc,ih,(r.good s).2.2 m (Nat.zero_le _)]

theorem mean_b (s : Bool) (v) :
    (1/(d:ℝ)) * (∑ i, F.b (r.conditional s i) v) = F.b (r.w s) v := by
  by_cases hv : ∃ n, v ∈ F.G n
  · obtain ⟨m,hm⟩ := hv
    simp_rw [fun f => F.layer_eq f hm]
    unfold Flow.atLayer
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : F.dst (m+1) y = v
    · simp only [if_pos e,r.mean_mass]
    simp [e]
  simp [Flow.b,hv]

theorem cond_le (s i v) :
    F.b (r.conditional s i) v ≤ d * F.b (r.w s) v := by
  rw [← r.mean_b,← mul_assoc,mul_one_div,div_self r.dpos.ne',one_mul]
  exact single_le_sum (fun j _ => (r.cond_good s j).nonneg v) (mem_univ i)

variable {n : W → V4} (p : Poles n (r.pole true) (r.pole false)) (hn : WallNormals n)
    (mass : ∀ s, ∀ t : Finset W, ∑ v ∈ t, (F.b (r.w s) v)^2 ≤ 1.028/d)

include mass in
theorem cond_square (s i) (t : Finset W) :
    ∑ v ∈ t, (F.b (r.conditional s i) v)^2 ≤ (d:ℝ)^2*(1.028/d) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass s t) (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun v _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ((r.cond_good s i).nonneg v) (r.cond_le s i v) 2

include mass hn in
theorem cond_sum (s i) :
    Summable (fun v => F.b (r.conditional s i) v * p.h v) := by
  apply summable_of_sum_le (c := ((d:ℝ)^2*(1.028/d) + ∑' v, (p.h v)^2)/2)
    (fun v => mul_nonneg ((r.cond_good s i).nonneg v) (p.h_nonneg hn v))
  intro t
  rw [le_div_iff₀ (by norm_num),mul_comm,mul_sum]
  apply le_trans _ (add_le_add (r.cond_square mass s i t)
    ((p.charges hn).1.sum_le_tsum t (fun _ _ => sq_nonneg _)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun v _ => by nlinarith only [sq_nonneg (F.b (r.conditional s i) v - p.h v)]

include mass hn in
theorem average (s) :
    HasSum (fun v => F.b (r.w s) v * p.h v)
      ((1/(d:ℝ)) * ∑ i, ∑' v, F.b (r.conditional s i) v * p.h v) := by
  have hh := (hasSum_sum (s:=univ) (f:=fun i v => F.b (r.conditional s i) v * p.h v)
    (a:=fun i => ∑' v, F.b (r.conditional s i) v * p.h v)
    (fun i _ => (r.cond_sum p hn mass s i).hasSum)).mul_left (1/(d:ℝ))
  simpa only [← sum_mul,← mul_assoc,r.mean_b] using hh

theorem pole_h (s) : p.h (r.pole s) = 0 := by
  cases s <;> simp [Poles.h,Off]

include hn in
theorem join (i : Fin d) :
    p.radial (r.pole true) (r.terminal i) + p.radial (r.pole false) (r.terminal i) = p.H := by
  obtain ⟨ht,hu⟩ := (p.time_band hn (r.off i)).1
  have hp := p.h_nonneg hn (r.terminal i)
  have he : p.timeAt (r.pole true) = 0 := by simp [Poles.timeAt,Off]
  have hf : p.timeAt (r.pole false) = p.H := by simp [Poles.timeAt,Off,r.ne.symm]
  have h1 : ¬ Off (r.pole true) (r.pole false) (r.pole true) := by simp [Off]
  have h2 : ¬ Off (r.pole true) (r.pole false) (r.pole false) := by simp [Off]
  simp only [Poles.radial,h1,h2,false_and,if_false,he,hf]
  rw [abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]
  ring

variable {C : ℝ} (hc : 1 ≤ C) (layers : ∀ m z, z ∈ F.G m → Off (r.pole true) (r.pole false) z)
    (links : ∀ m x, -lorentz (n (F.src m x)) (n (F.dst m x)) ≤ C)

include hn mass hc layers links in
theorem spoke (s i) :
    p.radial (r.pole s) (r.terminal i) ≤ p.h (r.terminal i) +
      2 * ∑' v, F.b (r.conditional s i) v * p.h v := by
  have h := p.radial_flow hn r.ne hc layers links (r.cond_good s i)
    (r.cond_square mass s i) (r.cond_init s i) (r.cond_one s i)
  rwa [r.pole_h,zero_add] at h

include hn mass hc layers links in
theorem together :
    p.H ≤ 2*((1/(d:ℝ)) * (∑ i, p.h (r.terminal i)) +
      ((∑' v, F.b (r.w true) v * p.h v) + (∑' v, F.b (r.w false) v * p.h v))) := by
  have h (i : Fin d) := add_le_add (r.spoke p hn mass hc layers links true i)
    (r.spoke p hn mass hc layers links false i)
  have a := sum_le_sum (s:=univ) fun i _ => h i
  simp_rw [r.join p hn] at a
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum] at a
  rw [(r.average p hn mass true).tsum_eq,(r.average p hn mass false).tsum_eq]
  have hd := r.dpos
  field_simp
  linarith only [a]

end CFMPA.LengthBudget.Double

