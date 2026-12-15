import Lean_Code.Foundations.Flow.Basic

/-! R1 §3. Every position, including repeated positions of the same
    unoriented edge, gets a separate coordinate of a dependent product.
    A frozen edge has one choice and inserts the empty list. -/
namespace CFMP7.Flow
open Finset
noncomputable section

section Branch
variable {J : Type} [Fintype J] [DecidableEq J] {Z : J → Type}
  [∀ j, Fintype (Z j)] (share : ∀ j, Z j → ℝ)

def branchMass (w : ℝ) (z : ∀ j, Z j) : ℝ := w * ∏ j, share j (z j)

omit [DecidableEq J] [∀ j, Fintype (Z j)] in
theorem branch_nonneg (w : ℝ) (hw : 0 ≤ w) (hs : ∀ j z, 0 ≤ share j z)
    (z : ∀ j, Z j) : 0 ≤ branchMass share w z :=
  mul_nonneg hw (prod_nonneg fun j _ => hs j _)

theorem branch_total (w : ℝ) (hs : ∀ j, ∑ z, share j z = 1) :
    ∑ z, branchMass share w z = w := by
  simp only [branchMass, ← Finset.mul_sum, ← Fintype.prod_sum, hs, prod_const_one, mul_one]

/-- Multiplication by a test function of a single position commutes with
    simultaneous independent splitting at all the other positions. -/
theorem marginal (w : ℝ) (hs : ∀ j, ∑ z, share j z = 1)
    (g : ∀ j, Z j → ℝ) (i : J) :
    ∑ z, branchMass share w z * g i (z i) =
      w * ∑ u, share i u * g i u := by
  let a : ∀ j, Z j → ℝ := fun j u => share j u * (if i = j then g j u else 1)
  have he (z : ∀ j, Z j) : branchMass share w z * g i (z i) = w * ∏ j, a j (z j) := by
    simp only [a, prod_mul_distrib, Fintype.prod_ite_eq, branchMass, mul_assoc]
  have hz (j : J) : ∑ u, a j u = if i = j then ∑ u, share j u * g j u else 1 := by
    by_cases h : i = j <;> simp [a, h, hs]
  simp only [he, ← Finset.mul_sum, ← Fintype.prod_sum, hz, Fintype.prod_ite_eq]

theorem positive_only {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (test : X → ℝ) :
    ∑ x ∈ univ.filter (fun x => 0 < w x), w x * test x = ∑ x, w x * test x := by
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  · rfl
  · rename_i h
    rw [le_antisymm (le_of_not_gt h) (hw x), zero_mul]

theorem positive_total (w : ℝ) (hw : 0 ≤ w) (hn : ∀ j z, 0 ≤ share j z)
    (hs : ∀ j, ∑ z, share j z = 1) :
    ∑ z ∈ univ.filter (fun z => 0 < branchMass share w z), branchMass share w z = w := by
  simpa only [mul_one, branch_total share w hs] using
    positive_only _ (branch_nonneg share w hw hn) (fun _ => 1)
end Branch

variable {α : Type} [DecidableEq α]

/-- Interleave gap insertions in order. The parent tag is retained outside
    the list, so sharing a vertex can never splice two different paths. -/
def insertAtGaps : (p : List α) → (Fin (p.length + 1) → List α) → List α
  | [], g => g 0
  | x :: xs, g => g 0 ++ x :: insertAtGaps xs (fun j => g j.succ)

theorem count_insertAtGaps (i : α) (p : List α) (g : Fin (p.length + 1) → List α) :
    (insertAtGaps p g).count i = p.count i + ∑ j, (g j).count i := by
  induction p with
  | nil => simp [insertAtGaps]
  | cons x xs ih =>
    rw [insertAtGaps, List.count_append, List.count_cons, List.count_cons, ih,
      Fin.sum_univ_succ (fun j => (g j).count i)]
    simp only [List.length_cons]
    ac_rfl

theorem branch_occurrences (p : List α) {Z : Fin (p.length + 1) → Type}
    [∀ j, Fintype (Z j)] (share : ∀ j, Z j → ℝ)
    (hs : ∀ j, ∑ z, share j z = 1) (ins : ∀ j, Z j → List α) (w : ℝ) (i : α) :
    ∑ z, branchMass share w z *
      ((insertAtGaps p (fun j => ins j (z j))).count i : ℝ) =
    w * (p.count i : ℝ) + ∑ j, w * ∑ u, share j u * ((ins j u).count i : ℝ) := by
  simp only [count_insertAtGaps, Nat.cast_add, Nat.cast_sum, mul_add, sum_add_distrib,
    ← sum_mul, branch_total share w hs]
  simp only [Finset.mul_sum]
  rw [sum_comm, add_right_inj]
  exact sum_congr rfl fun j _ => by
    simpa only [Finset.mul_sum] using marginal share w hs
      (fun j u => ((ins j u).count i : ℝ)) j

theorem old_weight (p : List α) {Z : Fin (p.length + 1) → Type}
    [∀ j, Fintype (Z j)] (share : ∀ j, Z j → ℝ)
    (hs : ∀ j, ∑ z, share j z = 1) (ins : ∀ j, Z j → List α) (w : ℝ) (i : α)
    (hfresh : ∀ j u, i ∉ ins j u) :
    ∑ z, branchMass share w z *
      ((insertAtGaps p (fun j => ins j (z j))).count i : ℝ) =
    w * (p.count i : ℝ) := by
  rw [branch_occurrences p share hs]
  simp [List.count_eq_zero_of_not_mem, hfresh]

end
end CFMP7.Flow
