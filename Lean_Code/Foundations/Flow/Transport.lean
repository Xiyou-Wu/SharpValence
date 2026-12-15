import Lean_Code.Foundations.Flow.Branch
import Lean_Code.Foundations.Flow.Star
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! R1 287–308. Simultaneous expansion retains each old branch as
    the first component of a sigma type. Zero-mass branches are harmless
    in sums and excluded from the positive support. -/
namespace CFMP7.Flow
open Finset
noncomputable section

inductive Gap (α : Type)
  | frozen
  | split (t : Row) (dst : Fin 4 → α)

variable {α σ τ : Type} [DecidableEq α] [Fintype σ] [DecidableEq τ]

def Gap.share : Gap α → Fin 4 → ℝ
  | .frozen => fun i => if i = 0 then 1 else 0
  | .split t _ => fraction t

def Gap.insert : Gap α → Fin 4 → List α
  | .frozen => fun _ => []
  | .split _ dst => fun i => [dst i]

omit [DecidableEq α] in
theorem Gap.nonneg (g : Gap α) (i : Fin 4) : 0 ≤ g.share i := by
  cases g with
  | frozen => simp only [share]; split <;> norm_num
  | split t _ => exact fraction_nonneg t i

omit [DecidableEq α] in
theorem Gap.total (g : Gap α) : ∑ i, g.share i = 1 := by
  cases g with
  | frozen => simp [share]
  | split t _ => exact fraction_total t

def Gap.gain (g : Gap α) (v : α) : ℝ :=
  ∑ i, g.share i * ((g.insert i).count v : ℝ)

theorem Gap.frozen_gain (v : α) : (frozen : Gap α).gain v = 0 := by
  simp [gain, insert]

theorem Gap.split_gain (v : α) (t : Row) (dst : Fin 4 → α) :
    (Gap.split t dst).gain v = ∑ i, if dst i = v then fraction t i else 0 := by
  simp [gain, share, insert, List.count_cons, mul_ite]

variable (mid : σ → List α)
abbrev Child := Σ p : σ, Fin ((mid p).length + 1) → Fin 4
abbrev Plan := ∀ p : σ, Fin ((mid p).length + 1) → Gap α

variable (plan : Plan mid) (w : σ → ℝ)

def newWeight (c : Child mid) := branchMass (fun j => (plan c.1 j).share) (w c.1) c.2

def newMid (c : Child mid) :=
  insertAtGaps (mid c.1) fun j => (plan c.1 j).insert (c.2 j)

omit [Fintype σ] [DecidableEq α] in
theorem weight_nonneg (hw : ∀ p, 0 ≤ w p) (c : Child mid) : 0 ≤ newWeight mid plan w c :=
  branch_nonneg _ _ (hw c.1) (fun j i => (plan c.1 j).nonneg i) _

omit [DecidableEq α] in
theorem preserve_tag (tag : σ → τ) (t : τ) :
    (∑ c : Child mid, if tag c.1 = t then newWeight mid plan w c else 0) =
      ∑ p, if tag p = t then w p else 0 := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : tag p = t
  · simp only [h, ↓reduceIte, newWeight]
    exact branch_total _ _ fun j => (plan p j).total
  · simp [h]

theorem new_through (i : α) :
    through (newMid mid plan) (newWeight mid plan w) i =
    through mid w i + ∑ p, ∑ j, w p * (plan p j).gain i := by
  unfold through
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => branch_occurrences (mid p) (fun j => (plan p j).share)
    (fun j => (plan p j).total) (fun j => (plan p j).insert) (w p) i

theorem preserve_through (i : α) (h : ∀ p j u, i ∉ (plan p j).insert u) :
    through (newMid mid plan) (newWeight mid plan w) i = through mid w i := by
  rw [new_through]
  simp [Gap.gain, List.count_eq_zero_of_not_mem, h]

/-- The actual new points in a positive branch. An auxiliary point never
    visited by such a branch is absent even if it is in the ambient type. -/
def support : Finset α :=
  (univ.filter (fun p => 0 < w p)).biUnion fun p => (mid p).toFinset

theorem mem_support (i : α) : i ∈ support mid w ↔ ∃ p, 0 < w p ∧ i ∈ mid p := by
  simp [support]

theorem through_pos (hw : ∀ p, 0 ≤ w p) (i : α) :
    0 < through mid w i ↔ i ∈ support mid w := by
  rw [mem_support]
  have h (p : σ) : 0 ≤ w p * ((mid p).count i : ℝ) :=
    mul_nonneg (hw p) (Nat.cast_nonneg _)
  constructor
  · intro hm
    by_contra hn
    have hz : through mid w i = 0 := by
      refine sum_eq_zero fun p _ => ?_
      rcases (hw p).eq_or_lt with he|ht
      · simp [← he]
      · have : i ∉ mid p := fun hi => hn ⟨p,ht,hi⟩
        simp [List.count_eq_zero_of_not_mem this]
    exact hm.ne' hz
  · rintro ⟨p,hp,hi⟩
    exact (mul_pos hp (Nat.cast_pos.mpr (List.count_pos_iff.mpr hi))).trans_le
      (single_le_sum (f := fun q => w q * ((mid q).count i : ℝ)) (fun q _ => h q) (mem_univ p))


theorem budget_support {b c : Fin 4 → Bool} (old : Finset α)
    (vs : List α) (ht : vs.toFinset = support mid w \ old) (hn : vs.Nodup)
    (tr : Trace (through mid w) (doubleSeed b c) vs) :
    Budget (support mid w \ old) (through mid w) := ht ▸ budget_of_trace tr hn

/- Each gap is either frozen or indexed by an undirected active edge.
    The same edge (including traversals in opposite directions) always
    uses the same tariff and destinations. -/
variable {ε : Type} [Fintype ε] [DecidableEq ε]
  (read : ∀ p : σ, Fin ((mid p).length + 1) → Option ε)
  (row : ε → Row) (dst : ε → Fin 4 → α)

def sharedPlan : Plan mid := fun p j =>
  match read p j with
  | none => .frozen
  | some e => .split (row e) (dst e)

def edgeMass (e : ε) : ℝ :=
  ∑ p, ∑ j, if read p j = some e then w p else 0

omit [Fintype σ] in
theorem shared_gain (i : α) (p : σ) (j : Fin ((mid p).length + 1)) :
    w p * (sharedPlan mid read row dst p j).gain i =
      ∑ e, (if read p j = some e then w p else 0) *
        (Gap.split (row e) (dst e)).gain i := by
  unfold sharedPlan
  cases h : read p j with
  | none => simp [Gap.frozen_gain]
  | some e => simp [ite_mul]

theorem edge_transport (i : α) :
    through (newMid mid (sharedPlan mid read row dst))
      (newWeight mid (sharedPlan mid read row dst) w) i =
    through mid w i + ∑ e, edgeMass mid w read e *
      (∑ k, if dst e k = i then fraction (row e) k else 0) := by
  rw [new_through, add_right_inj]
  simp_rw [shared_gain mid w read row dst i, edgeMass, Finset.sum_mul, Gap.split_gain]
  symm
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

end
end CFMP7.Flow
