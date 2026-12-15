import Lean_Code.Proofs.Volume.Resum

/-! R2 2258–2262: the formal solution is an actual positive solution. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical

variable {T : Type} [Fintype T] {P : Pairing T} {Y : Edge P → ℝ}
  {ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ}

theorem geo : HasSum (fun n : ℕ => (1/4:ℝ)^n) (4/3) := by
  convert hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num) using 1
  norm_num

def Small (P : Pairing T) (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ) (Y : Edge P → ℝ) :=
  ∀ k e, |w P ψ Y k e| ≤ (1/4:ℝ)^k

theorem Small.sums (h : Small P ψ Y) (e) : HasSum (fun k => w P ψ Y k e) (W P ψ Y e) :=
  (Summable.of_norm_bounded geo.summable
    (fun k => by rw [Real.norm_eq_abs]; exact h k e)).hasSum

theorem Small.window (h : Small P ψ Y) (e) : 0 < W P ψ Y e ∧ W P ψ Y e ≤ 2 := by
  have hb (k) : ‖w P ψ Y (k+1) e‖ ≤ (1/4:ℝ)^k * (1/4) := by
    rw [Real.norm_eq_abs,← pow_succ]
    exact h _ _
  have hs := geo.mul_right (1/4:ℝ)
  have he := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs.summable
  have ht := (norm_tsum_le_tsum_norm he).trans
    ((he.tsum_le_tsum hb hs.summable).trans hs.tsum_eq.le)
  rw [Real.norm_eq_abs] at ht
  rw [W,(h.sums e).summable.tsum_eq_zero_add,w_zero]
  constructor <;> linarith only [abs_le.mp ht]

theorem Small.rows_bound (h : Small P ψ Y) (hY : ∀ a, 0 ≤ Y a)
    {δ : ℝ} (hd : 0 < δ) (hy : ∀ a, Y a ≤ δ/4) (t : T) :
    Summable (fun n => ‖rows P ψ Y t n‖) ∧ (∑' n, ‖rows P ψ Y t n‖) ≤ δ ∧
    (∑' n, rows P ψ Y t n) = pull P (fun e => Y e * (W P ψ Y e)^2) t := by
  have hs := (productSum geo geo).mul_left (δ/4)
  have hb (n : ℕ × ℕ) : ‖rows P ψ Y t n‖ ≤ δ/4 * ((1/4:ℝ)^n.1 * (1/4:ℝ)^n.2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    let e := read P (t,i)
    change ‖Y e * (w P ψ Y n.1 e * w P ψ Y n.2 e)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hY e)]
    exact mul_le_mul (hy e) (mul_le_mul (h _ _) (h _ _) (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)
  have hh := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs.summable
  refine ⟨hh,(hh.tsum_le_tsum hb hs.summable).trans (hs.tsum_eq.le.trans (by linarith)),?_⟩
  funext i
  rw [tsum_apply hh.of_norm]
  let e := read P (t,i)
  change _ = Y e * (W P ψ Y e)^2
  rw [pow_two]
  exact ((productSum (h.sums e) (h.sums e)).mul_left (Y e)).tsum_eq

def Cauchy (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ) (δ : ℝ) :=
  ∀ i (u : ℕ × ℕ → Six), Summable (fun n => ‖u n‖) → (∑' n, ‖u n‖) ≤ δ →
    HasSum (fun p : Words => ψ i p.1 (fun t => u (p.2 t))) (1-Hessian.H i (∑' n, u n))

theorem Small.solve (h : Small P ψ Y) (hz : ∀ i, ψ i 0 = 0)
    {δ : ℝ} (hd : 0 < δ) (hy : ∀ a, Y a ≤ δ/4) (hY : ∀ a, 0 ≤ Y a)
    (hc : Cauchy ψ δ) (e) :
    W P ψ Y e * mean P (fun s =>
      Hessian.H s.2 (pull P (fun a => Y a * (W P ψ Y a)^2) s.1)) e = 1 := by
  refine fixed_point hz (fun a => (h.sums a).summable) (fun s => ?_) e
  obtain ⟨h1,h2,h3⟩ := h.rows_bound hY hd hy s.1
  rw [← h3]
  exact hc _ _ h1 h2

end CFMPA.Volume.Series
