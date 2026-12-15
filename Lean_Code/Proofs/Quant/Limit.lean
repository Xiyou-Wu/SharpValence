import Lean_Code.Proofs.Quant.Turn

/-! R2 §§5–6, the two passages to infinite sums. -/
namespace CFMPA.Quant
open Finset Filter Real
open scoped Topology
noncomputable section

theorem telescoping {E B : ℕ → ℝ} (step : ∀ n, E (n+1) + B n ≤ E n)
    (n : ℕ) : (∑ i ∈ range n, B i) + E n ≤ E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih,step n]

theorem infinite_energy {E B : ℕ → ℝ} (step : ∀ n, E (n+1) + B n ≤ E n)
    (hn : ∀ n, 0 ≤ E n) (hb : ∀ n, 0 ≤ B n) :
    Summable B ∧ (∑' i, B i) ≤ E 0 ∧ Tendsto B atTop (𝓝 0) := by
  have he (n) : (∑ i ∈ range n, B i) ≤ E 0 := by
    linarith only [telescoping step n,hn n]
  have hs := summable_of_sum_range_le hb he
  exact ⟨hs,Real.tsum_le_of_sum_range_le hb he,hs.tendsto_atTop_zero⟩

theorem max_decay {x : ℕ → ℝ} (a : ℝ) (h0 : x 0 ≤ a)
    (h : ∀ n, x (n+1) ≤ 0.46*x n) (n : ℕ) : x n ≤ a*0.46^n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ]
    linarith only [ih,h n]

/-- A direct quadratic bound, obtained by substituting w = h/K
in the small-weight radial inequality. -/
theorem width_sq {K h : ℝ} (hk : 1 ≤ K) (hh : 0 ≤ h) (hh' : h ≤ 0.13*K) :
    h^2 ≤ 3*K*charge h := by
  have hk0 : 0 < K := by linarith
  have hy := radial_charge (div_nonneg hh hk0.le) ((div_le_iff₀ hk0).mpr hh') h
  have he := mul_le_mul_of_nonneg_right hy (sq_nonneg K)
  field_simp at he
  have ht := mul_le_mul_of_nonneg_left hk (sq_nonneg h)
  apply le_of_mul_le_mul_left _ hk0
  nlinarith only [he,ht,sq_nonneg h]

variable {ι : Type}

theorem disk_widths {L : ℝ} {z : ι → ℂ} {r : ι → ℝ}
    (hl : 0 < L) (hr : ∀ i, 0 < r i)
    (hband : ∀ i, 1 ≤ ‖z i‖-r i ∧ ‖z i‖+r i ≤ exp L)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Metric.ball (z i) (r i)) (Metric.ball (z j) (r j))) :
    let h := halfWidth z r
    Summable (fun i => (h i)^2) ∧ Summable (fun i => (spread (h i))^2) := by
  intro h
  have hs (i) : r i < ‖z i‖ := by linarith [(hband i).1]
  have hn (i) : 0 ≤ h i :=
    div_nonneg (CFMP7.Annulus.width_nonneg (hr i).le (hs i)) (by norm_num)
  have hu (i) : h i ≤ L/2 := by
    unfold h halfWidth
    rw [CFMP7.Annulus.width_eq (hr i).le (hs i)]
    have he := log_le_log (by have := hr i; positivity) (hband i).2
    rw [log_exp] at he
    linarith [log_nonneg (hband i).1]
  have hp (s : Finset ι) : (∑ i ∈ s, charge (h i)) ≤ L := by
    have hpack := CFMP7.Annulus.plane_packing (S := s) hl (fun i _ => hr i)
      (fun i _ => hband i) (fun i _ j _ => hdisj i j)
    exact CFMP7.Annulus.total_of_disk_integrals (S := s)
      (fun i _ => ⟨(hr i).le,hs i⟩) (fun i _ => rfl) hpack
  constructor
  · apply summable_of_sum_le (c := 3*(1+4*L)*L) (fun _ => sq_nonneg _)
    intro s
    apply le_trans _ (mul_le_mul_of_nonneg_left (hp s) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun i _ => width_sq (by linarith) (hn i) (by linarith [hu i])
  · apply summable_of_sum_le (c := 2*L) (fun _ => sq_nonneg _)
    intro s
    apply le_trans _ (mul_le_mul_of_nonneg_left (hp s) (by norm_num))
    rw [mul_sum]
    exact sum_le_sum fun i _ => spread_sq (hn i)

theorem layer_sums {b : ι → ℝ} {S : ℝ}
    (hb : ∀ s : Finset ι, ∑ i ∈ s, (b i)^2 ≤ S)
    (G : ℕ → Finset ι) (hg : ∀ m n, m ≠ n → Disjoint (G m) (G n)) :
    Summable (fun n => ∑ i ∈ G n, (b i)^2) := by
  classical
  apply summable_of_sum_le (c := S) (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  intro s
  have he : (↑s : Set ℕ).PairwiseDisjoint G := fun m _ n _ => hg m n
  rw [← sum_biUnion he]
  exact hb _

theorem subflow_bound {b c : ι → ℝ} {S q : ℝ} (hq : 0 < q)
    (hc : ∀ i, 0 ≤ c i) (hbc : ∀ i, q*c i ≤ b i)
    (hb : ∀ s : Finset ι, ∑ i ∈ s, (b i)^2 ≤ S)
    (s : Finset ι) : ∑ i ∈ s, (c i)^2 ≤ S/q^2 := by
  rw [le_div_iff₀ (by positivity),mul_comm,mul_sum]
  refine le_trans (sum_le_sum ?_) (hb s)
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hq.le (hc i)) (hbc i) _

/-- Last-generation edge error. The radius budget is needed only within each
generation, and its value is independent of the generation. -/
theorem edge_error {b r : ι → ℝ} {R : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, 0 ≤ r i)
    (G : ℕ → Finset ι) (hg : Summable (fun n => ∑ i ∈ G n, (b i)^2))
    (hR : ∀ n, ∑ i ∈ G n, (r i)^2 ≤ R) :
    Tendsto (fun n => ∑ i ∈ G n, b i*r i) atTop (𝓝 0) := by
  have hv := (hg.tendsto_atTop_zero.mul_const R).sqrt
  rw [zero_mul,Real.sqrt_zero] at hv
  refine squeeze_zero (fun n => sum_nonneg fun i _ => mul_nonneg (hb i) (hr i)) ?_ hv
  intro n
  apply Real.le_sqrt_of_sq_le
  exact (sum_mul_sq_le_sq_mul_sq (G n) b r).trans
    (mul_le_mul_of_nonneg_left (hR n) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Uniform in the finite set of layers already included in the projection.
No exhaustion assumption is needed for an upper bound by the whole sum. -/
theorem displacement {b r u : ι → ℝ} {S R D base C : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 ≤ u i)
    (hS : ∀ s : Finset ι, ∑ i ∈ s, (b i)^2 ≤ S)
    (hu2 : Summable (fun i => (u i)^2))
    (G T : ℕ → Finset ι) (hg : ∀ m n, m ≠ n → Disjoint (G m) (G n))
    (hR : ∀ n, ∑ i ∈ G n, (r i)^2 ≤ R)
    (hwalk : ∀ᶠ n in atTop, D ≤ base + 2*(∑ i ∈ T n, b i*u i) +
      C*(∑ i ∈ G n, b i*r i)) :
    D ≤ base + 2*(∑' i, b i*u i) := by
  have hbu (i) := mul_nonneg (hb i) (hu i)
  have hs : Summable (fun i => b i*u i) := by
    apply summable_of_sum_le (c := (S + ∑' i, (u i)^2)/2) hbu
    intro s
    rw [le_div_iff₀ (by norm_num),mul_comm,mul_sum]
    apply le_trans _ (add_le_add (hS s) (hu2.sum_le_tsum s (fun _ _ => sq_nonneg _)))
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (b i-u i)]
  have he := (edge_error hb hr G (layer_sums hS G hg) hR).const_mul C
  rw [mul_zero] at he
  have ht := he.const_add (base + 2*(∑' i, b i*u i))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [hwalk] with n hn
  linarith only [hn,hs.sum_le_tsum (T n) (fun i _ => hbu i)]

end
end CFMPA.Quant
