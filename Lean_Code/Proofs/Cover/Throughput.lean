import Lean_Code.Proofs.Quant.Limit

/-! R2 §§5–6. Tickets are distinct occurrences, so coincident edges
and repeated visits retain their multiplicity. For each share the first
and second directed segments are paired by an involution. -/
noncomputable section
namespace CFMPA.Cover
open Finset
open scoped Classical

structure Flow (V : Type) where
  X : ℕ → Type
  finite : ∀ n, Fintype (X n)
  G : ℕ → Finset V
  apart : ∀ m n, m ≠ n → Disjoint (G m) (G n)
  src : ∀ n, X n → V
  dst : ∀ n, X n → V
  parent : ∀ n, X (n+1) → X n
  first : ∀ n, X (n+1) → Prop
  twin : ∀ n, X (n+1) → X (n+1)
  inv : ∀ n, Function.Involutive (twin n)
  flips : ∀ n y, first n (twin n y) ↔ ¬ first n y
  old : ∀ n y, parent n (twin n y) = parent n y
  start : ∀ n y, first n y → src (n+1) y = src n (parent n y)
  stop : ∀ n y, first n y → dst (n+1) (twin n y) = dst n (parent n y)
  mid : ∀ n y, first n y → src (n+1) (twin n y) = dst (n+1) y
  new : ∀ n y, first n y → dst (n+1) y ∈ G n
  share : ∀ n, X (n+1) → ℝ
  pos : ∀ n y, 0 ≤ share n y
  equal : ∀ n y, share n (twin n y) = share n y
  norm : ∀ n x, letI := finite (n+1)
                 ∑ y : X (n+1), (if first n y ∧ parent n y = x then share n y else 0) = 1

namespace Flow
variable {V : Type} (p : Flow V)
attribute [local instance] Flow.finite

abbrev Mass := ∀ n, p.X n → ℝ

def Good (w : p.Mass) (k : ℕ) :=
  (∀ n y, 0 ≤ w n y) ∧ (∀ n, n < k → ∀ y, w n y = 0) ∧
  ∀ n, k ≤ n → ∀ y, w (n+1) y = w n (p.parent n y) * p.share n y

def fronts (n : ℕ) := univ.filter (p.first n)

def atLayer (w : p.Mass) (n : ℕ) (v : V) :=
  ∑ y ∈ p.fronts n, if p.dst (n+1) y = v then w (n+1) y else 0

def b (w : p.Mass) (v : V) :=
  if h : ∃ n, v ∈ p.G n then p.atLayer w h.choose v else 0

theorem layer_eq (w : p.Mass) {v : V} {n : ℕ} (h : v ∈ p.G n) :
    p.b w v = p.atLayer w n v := by
  have H : ∃ n, v ∈ p.G n := ⟨_,h⟩
  have eq : H.choose = n := by
    by_contra he
    exact disjoint_left.mp (p.apart _ _ he) H.choose_spec h
  rw [b,dif_pos H,eq]

theorem layer_sum (w : p.Mass) (n : ℕ) (u : V → ℝ) :
    ∑ v ∈ p.G n, p.b w v * u v =
      ∑ y ∈ p.fronts n, w (n+1) y * u (p.dst (n+1) y) := by
  calc
    _ = ∑ v ∈ p.G n, ∑ y ∈ p.fronts n,
        (if p.dst (n+1) y = v then w (n+1) y else 0) * u v :=
      sum_congr rfl fun v hv => by rw [p.layer_eq w hv,atLayer,sum_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      simp [ite_mul,p.new n y (mem_filter.mp hy).2]

theorem split_sum (n : ℕ) (f : p.X (n+1) → ℝ) :
    (∑ y, f y) = ∑ y ∈ p.fronts n, (f y + f (p.twin n y)) := by
  have eq : (p.fronts n).image (p.twin n) = univ.filter (fun y => ¬ p.first n y) := by
    ext y
    simp only [fronts,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨x,h,rfl⟩;simpa [p.flips]
    intro h
    exact ⟨p.twin n y,(p.flips n y).mpr h,p.inv n y⟩
  rw [sum_add_distrib,← sum_image (p.inv n).injective.injOn,eq]
  exact (sum_filter_add_sum_filter_not univ (p.first n) f).symm

variable {p} {k : ℕ} {w : p.Mass}

theorem Good.nonneg (h : p.Good w k) (v : V) : 0 ≤ p.b w v := by
  unfold b atLayer
  split
  · exact sum_nonneg fun y _ => by split; exact h.1 _ _;exact le_rfl
  exact le_rfl

theorem Good.twin (h : p.Good w k) {n : ℕ} (hn : k ≤ n) (y : p.X (n+1)) :
    w (n+1) (p.twin n y) = w (n+1) y := by
  rw [h.2.2 n hn,h.2.2 n hn,p.old,p.equal]

theorem Good.mean (h : p.Good w k) {n : ℕ} (hn : k ≤ n) (f : p.X n → ℝ) :
    ∑ x, w n x * f x = ∑ y ∈ p.fronts n, w (n+1) y * f (p.parent n y) := by
  calc
    _ = ∑ x, ∑ y : p.X (n+1), (if p.first n y ∧ p.parent n y = x then p.share n y else 0)
          * (w n x * f x) := sum_congr rfl fun x _ => by rw [←sum_mul,p.norm,one_mul]
    _ = _ := by
      rw [sum_comm,fronts,sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : p.first n y
      · simp [hy,ite_mul,h.2.2 n hn,mul_assoc,mul_left_comm]
      simp [hy]

end Flow
end CFMPA.Cover
