import Lean_Code.Proofs.Cover.Throughput

/-! R2 Lemma 6.2. Expected excess over the two endpoint allowances
telescopes down a tree of successive refinements. -/
noncomputable section
namespace CFMPA.Cover.Flow
open Finset Filter
open scoped Classical
attribute [local instance] Flow.finite
variable {V : Type} {p : Flow V} {k : ℕ} {w : p.Mass}

variable (p) in
def seen (n : ℕ) := (range n).biUnion p.G

theorem seen_succ (n : ℕ) : p.seen (n+1) = p.seen n ∪ p.G n := by
  rw [seen,seen,range_add_one,biUnion_insert,union_comm]

theorem seen_disjoint (n : ℕ) : Disjoint (p.seen n) (p.G n) := by
  refine disjoint_left.mpr ?_
  intro v hv h
  obtain ⟨m,hm,hv⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (p.apart _ _ (mem_range.mp hm).ne) hv h

variable (p) in
def after (k : ℕ) (u : p.Mass) (v : V) := if v ∈ p.seen k then 0 else p.b u v

theorem after_eq {n : ℕ} (hn : k ≤ n) {v} (h : v ∈ p.G n) :
    p.after k w v = p.b w v := by
  refine if_neg fun hv => ?_
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (p.apart _ _ ((mem_range.mp hi).trans_le hn).ne) he h

theorem after_sum {n : ℕ} (hn : k ≤ n) (u : V → ℝ) :
    ∑ v ∈ p.G n, p.after k w v * u v =
      ∑ y ∈ p.fronts n, w (n+1) y * u (p.dst (n+1) y) := by
  rw [←p.layer_sum]
  exact sum_congr rfl fun v h => by rw [after_eq hn h]

variable (h : p.Good w k) {u r : V → ℝ} {S R C : ℝ} (f : p.Mass)
include h

theorem Good.after_nonneg (v : V) : 0 ≤ p.after k w v := by
  unfold after
  split
  · exact le_rfl
  exact h.nonneg v

theorem Good.after_le (v : V) : p.after k w v ≤ p.b w v := by
  unfold after
  split
  · exact h.nonneg v
  exact le_rfl

theorem Good.step {n : ℕ} (hn : k ≤ n)
    (ht : ∀ y, p.first n y → f n (p.parent n y) ≤
      f (n+1) y + f (n+1) (p.twin n y) + 2*u (p.dst (n+1) y)) :
    ∑ x, w n x * f n x ≤ (∑ y, w (n+1) y * f (n+1) y) +
      2 * ∑ v ∈ p.G n, p.after k w v * u v := by
  rw [h.mean hn,p.split_sum n,after_sum hn,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  rw [h.twin hn]
  linarith only [mul_le_mul_of_nonneg_left (ht y (mem_filter.mp hy).2) (h.1 _ y)]

theorem Good.terminal {n : ℕ} (hn : k ≤ n)
    (he : ∀ y, p.first n y → f (n+1) y + f (n+1) (p.twin n y) ≤ 2*C*r (p.dst (n+1) y)) :
    ∑ y, w (n+1) y * f (n+1) y ≤ 2*C * ∑ v ∈ p.G n, p.after k w v * r v := by
  rw [p.split_sum n,after_sum hn,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [h.twin hn]
  linarith only [mul_le_mul_of_nonneg_left (he y (mem_filter.mp hy).2) (h.1 _ y)]

theorem Good.telescope (hu : ∀ i, 0 ≤ u i)
    (ht : ∀ n, k ≤ n → ∀ y, p.first n y → f n (p.parent n y) ≤
      f (n+1) y + f (n+1) (p.twin n y) + 2*u (p.dst (n+1) y))
    {n : ℕ} (hn : k ≤ n) :
    ∑ x, w k x * f k x ≤ (∑ y, w n y * f n y) +
      2 * ∑ v ∈ p.seen n, p.after k w v * u v := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun v _ => mul_nonneg (h.after_nonneg v) (hu v)))
  | succ n hn ih =>
    rw [seen_succ,sum_union (seen_disjoint n)]
    linarith only [ih,h.step f hn (ht n hn)]

theorem Good.cost
    (ht : ∀ n, k ≤ n → ∀ y, p.first n y → f n (p.parent n y) ≤
      f (n+1) y + f (n+1) (p.twin n y) + 2*u (p.dst (n+1) y))
    (he : ∀ᶠ n in atTop, ∀ y, p.first n y →
      f (n+1) y + f (n+1) (p.twin n y) ≤ 2*C*r (p.dst (n+1) y))
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 ≤ u i)
    (hS : ∀ s : Finset V, ∑ i ∈ s, (p.after k w i)^2 ≤ S)
    (hu2 : Summable (fun i => (u i)^2))
    (hR : ∀ n, ∑ i ∈ p.G n, (r i)^2 ≤ R) :
    ∑ x, w k x * f k x ≤ 2 * ∑' v, p.after k w v * u v := by
  rw [←zero_add (2 * _)]
  refine Quant.displacement (C := 2*C) h.after_nonneg hr hu hS hu2 p.G (fun n => p.seen (n+1))
    p.apart hR ?_
  filter_upwards [he,eventually_ge_atTop k] with n he hn
  linarith only [h.terminal f hn he,h.telescope f hu ht (Nat.le_succ_of_le hn)]

omit h in
def excess (D : V → V → ℝ) (u : V → ℝ) (p : Flow V) : p.Mass :=
  fun n x => D (p.src n x) (p.dst n x) - (u (p.src n x) + u (p.dst n x))

theorem Good.radial_after {i j : V}
    (hi : ∀ x, 0 < w k x → p.src k x = i ∧ p.dst k x = j) (one : ∑ x, w k x = 1)
    {D : V → V → ℝ} (hc : 0 ≤ C)
    (ht : ∀ n z, z ∈ p.G n → ∀ x y, D x y ≤ D x z + D z y)
    (he : ∀ n x, D (p.src n x) (p.dst n x) ≤ u (p.src n x) + u (p.dst n x) +
      C * min (r (p.src n x)) (r (p.dst n x)))
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 ≤ u i)
    (hS : ∀ s : Finset V, ∑ i ∈ s, (p.after k w i)^2 ≤ S)
    (hu2 : Summable (fun i => (u i)^2))
    (hR : ∀ n, ∑ i ∈ p.G n, (r i)^2 ≤ R) :
    D i j ≤ u i + u j + 2 * ∑' v, p.after k w v * u v := by
  have eq : ∑ x, w k x * excess D u p k x = D i j - (u i+u j) := by
    calc
      _ = ∑ x, w k x * (D i j - (u i+u j)) := by
        refine sum_congr rfl fun x _ => ?_
        rcases (h.1 k x).eq_or_lt with hz|pos
        · rw [← hz,zero_mul,zero_mul]
        rw [excess,(hi x pos).1,(hi x pos).2]
      _ = _ := by rw [←sum_mul,one,one_mul]
  rw [add_comm (u i + u j),←sub_le_iff_le_add,←eq]
  refine h.cost (excess D u p) (C := C) ?_ (Eventually.of_forall ?_) hr hu hS hu2 hR
  · intro n _ y hy
    simp only [excess,p.start n y hy,p.stop n y hy,p.mid n y hy]
    linarith only [ht n _ (p.new n y hy) (p.src n (p.parent n y)) (p.dst n (p.parent n y))]
  intro n y hy
  have a (x) := (he (n+1) x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_right _ _) hc))
  have b (x) := (he (n+1) x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_left _ _) hc))
  unfold excess
  have e := b (p.twin n y)
  rw [p.mid n y hy] at e ⊢
  linarith only [a y,e]

theorem Good.radial {i j : V}
    (hi : ∀ x, 0 < w k x → p.src k x = i ∧ p.dst k x = j) (one : ∑ x, w k x = 1)
    {D : V → V → ℝ} (hc : 0 ≤ C)
    (ht : ∀ n z, z ∈ p.G n → ∀ x y, D x y ≤ D x z + D z y)
    (he : ∀ n x, D (p.src n x) (p.dst n x) ≤ u (p.src n x) + u (p.dst n x) +
      C * min (r (p.src n x)) (r (p.dst n x)))
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 ≤ u i)
    (hS : ∀ s : Finset V, ∑ i ∈ s, (p.b w i)^2 ≤ S)
    (hu2 : Summable (fun i => (u i)^2))
    (hR : ∀ n, ∑ i ∈ p.G n, (r i)^2 ≤ R) :
    D i j ≤ u i + u j + 2 * ∑' v, p.b w v * u v := by
  have H := h.radial_after hi one hc ht he hr hu (S := S)
    (fun s => le_trans (sum_le_sum fun v _ => pow_le_pow_left₀ (h.after_nonneg v) (h.after_le v) 2)
      (hS s)) hu2 hR
  have hs : Summable (fun v => p.b w v*u v) := by
    apply summable_of_sum_le (c := (S + ∑' i, (u i)^2)/2)
      (fun v => mul_nonneg (h.nonneg v) (hu v))
    intro s
    rw [le_div_iff₀ (by norm_num),mul_comm,mul_sum]
    apply le_trans _ (add_le_add (hS s) (hu2.sum_le_tsum s (fun _ _ => sq_nonneg _)))
    rw [←sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (p.b w i-u i)]
  have he' (v : V) := mul_le_mul_of_nonneg_right (h.after_le v) (hu v)
  have hc' := Summable.tsum_le_tsum he'
    (Summable.of_nonneg_of_le (fun v => mul_nonneg (h.after_nonneg v) (hu v)) he' hs) hs
  linarith only [H,hc']

end CFMPA.Cover.Flow
