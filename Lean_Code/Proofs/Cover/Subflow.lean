import Lean_Code.Proofs.Cover.FlowCost

/-! R2 Lemma 6.2. Condition a flow at any generation on an arbitrary
set of occurrences, including the complete fiber of a directed edge. -/
noncomputable section
namespace CFMPA.Cover.Flow
open Finset Filter
open scoped Classical
attribute [local instance] Flow.finite
variable {V : Type} {p : Flow V} {k : ℕ} {w : p.Mass}

variable (p) in
def stream (k : ℕ) (a : p.X k → ℝ) : p.Mass
  | 0 => if h : k = 0 then h ▸ a else fun _ => 0
  | n+1 => if h : k = n+1 then h ▸ a else fun y => stream k a n (p.parent n y) * p.share n y

theorem stream_init (a : p.X k → ℝ) : p.stream k a k = a := by
  cases k <;> simp [stream]

theorem stream_early (a : p.X k → ℝ) {n : ℕ} (hn : n < k) (x : p.X n) :
    p.stream k a n x = 0 := by
  induction n with
  | zero => rw [stream,dif_neg hn.ne']
  | succ n ih =>
    rw [stream,dif_neg hn.ne']
    simp [ih (by omega)]

theorem stream_next (a : p.X k → ℝ) {n : ℕ} (hn : k ≤ n) (x : p.X (n+1)) :
    p.stream k a (n+1) x = p.stream k a n (p.parent n x) * p.share n x := by
  rw [stream,dif_neg (show k ≠ n+1 by omega)]

theorem stream_good {a : p.X k → ℝ} (ha : ∀ i, 0 ≤ a i) : p.Good (p.stream k a) k := by
  refine ⟨?_,fun _ hn => stream_early a hn,fun _ hn => stream_next a hn⟩
  intro n
  rcases lt_or_ge n k with h|h
  · intro x;rw [stream_early a h]
  induction n,h using Nat.le_induction with
  | base => rwa [stream_init]
  | succ n h ih =>
    intro x
    rw [stream_next a h]
    exact mul_nonneg (ih _) (p.pos _ _)

variable {j : ℕ} {a : p.X k → ℝ} {q : ℝ} (h : p.Good w j)
include h

theorem Good.dominated (hj : j ≤ k) (ha : ∀ i, q*a i ≤ w k i) (n) (x : p.X n) :
    q * p.stream k a n x ≤ w n x := by
  rcases lt_or_ge n k with e|e
  · rw [stream_early a e,mul_zero]
    exact h.1 _ _
  induction n,e using Nat.le_induction with
  | base => rw [stream_init];exact ha _
  | succ n e ih =>
    rw [stream_next a e,h.2.2 n (hj.trans e),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih _) (p.pos _ _)

theorem Good.qb (hj : j ≤ k) (ha : ∀ i, q*a i ≤ w k i) (v) :
    q * p.b (p.stream k a) v ≤ p.b w v := by
  unfold b atLayer
  split
  · rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    split
    · exact h.dominated hj ha _ _
    simp
  simp

theorem Good.qafter (hj : j ≤ k) (ha : ∀ i, q*a i ≤ w k i) (v) :
    q * p.after k (p.stream k a) v ≤ p.after j w v := by
  unfold after
  split
  · rw [mul_zero]
    split
    · exact le_rfl
    exact h.nonneg v
  next h' =>
    have hv : v ∉ p.seen j := by
      intro hm
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hm
      exact h' (mem_biUnion.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le hj),he⟩)
    rw [if_neg hv]
    exact h.qb hj ha v

theorem Good.subflow (hj : j ≤ k) (s : Finset (p.X k))
    (hq : 0 < ∑ x ∈ s, w k x) :
    ∃ c : p.Mass, p.Good c k ∧ (∑ x, c k x = 1) ∧
      (∀ x, c k x = if x ∈ s then w k x / (∑ y ∈ s, w k y) else 0) ∧
      (∀ v, (∑ x ∈ s, w k x) * p.after k c v ≤ p.b w v) := by
  let a (x : p.X k) := if x ∈ s then w k x / (∑ y ∈ s, w k y) else 0
  have ha (x) : 0 ≤ a x := by
    unfold a;split
    · exact div_nonneg (h.1 _ _) hq.le
    exact le_rfl
  refine ⟨_,stream_good ha,?_,?_,fun v => (h.qafter hj ?_ v).trans (h.after_le v)⟩
  · rw [stream_init]
    unfold a
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,←sum_div,div_self hq.ne']
  · rw [stream_init];intro x;rfl
  intro i
  unfold a
  split
  · rw [mul_div_cancel₀ _ hq.ne']
  rw [mul_zero];exact h.1 _ _

theorem Good.edge {i t : V} (hj : j ≤ k)
    (s : Finset (p.X k)) (hq : 0 < ∑ x ∈ s, w k x)
    (hs : ∀ x ∈ s, p.src k x = i ∧ p.dst k x = t)
    {u r : V → ℝ} {D : V → V → ℝ} {C S R : ℝ} (hc : 0 ≤ C)
    (ht : ∀ n z, z ∈ p.G n → ∀ x y, D x y ≤ D x z + D z y)
    (he : ∀ n x, D (p.src n x) (p.dst n x) ≤ u (p.src n x) + u (p.dst n x) +
      C * min (r (p.src n x)) (r (p.dst n x)))
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 ≤ u i)
    (hS : ∀ s : Finset V, ∑ i ∈ s, (p.b w i)^2 ≤ S)
    (hu2 : Summable (fun i => (u i)^2))
    (hR : ∀ n, ∑ i ∈ p.G n, (r i)^2 ≤ R) :
    ∃ c : p.Mass, p.Good c k ∧ (∑ x, c k x = 1) ∧
      (∀ x, c k x = if x ∈ s then w k x / (∑ y ∈ s, w k y) else 0) ∧
      (∀ v, (∑ x ∈ s, w k x) * p.after k c v ≤ p.b w v) ∧
      D i t ≤ u i + u t + 2 * ∑' v, p.after k c v * u v := by
  obtain ⟨c,hc',e,eq,hb⟩ := h.subflow hj s hq
  refine ⟨c,hc',e,eq,hb,hc'.radial_after ?_ e hc ht he hr hu
    (Quant.subflow_bound hq hc'.after_nonneg hb hS) hu2 hR⟩
  intro x hx
  apply hs
  by_contra hn
  rw [eq,if_neg hn] at hx
  exact lt_irrefl _ hx

end CFMPA.Cover.Flow
