import Lean_Code.Foundations.Flow.Local
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Composition of the two bounds over a finite trace. Receipts match
    outlets by permutation with unused outlets allowed. Each new mark
    is counted once even if multiple sources reach it. -/
namespace CFMP7.Flow
open Side Row
noncomputable section

def outlets (e : Edge) : List Inlet := [(e,0), (e,1), (e,2), (e,3)]

theorem charge_outlets (l : List Edge) :
    ((l.flatMap outlets).map payment).sum ≤ (l.map debit).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    refine add_le_add ?_ ih
    simpa [outlets, payment, value, factor, debit, Fin.sum_univ_succ] using split_cost e.1 e.2

theorem drop_nonneg {α : Type} {a b : List α} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : a.Sublist b) : (a.map f).sum ≤ (b.map f).sum := by
  apply (h.map f).sum_le_sum
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact hf i

theorem matched_payments {used unused : List Inlet} {edges : List Edge}
    (h : (used ++ unused).Perm (edges.flatMap outlets)) :
    (used.map payment).sum ≤ (edges.map debit).sum := by
  refine (drop_nonneg payment payment_nonneg (List.sublist_append_left used unused)).trans ?_
  rw [(h.map payment).sum_eq]
  exact charge_outlets edges

variable {α : Type} {μ : α → ℝ} {vs : List α} {edges : List Edge}
  {recv : α → List Inlet} {send : α → List Edge} {T : ℝ}

theorem bill_layer (h : ∀ i ∈ vs, Fan (recv i) (send i) (μ i)) :
    (vs.map fun i => μ i ^ 2).sum + ((vs.flatMap send).map debit).sum ≤
    ((vs.flatMap recv).map payment).sum := by
  induction vs with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp h
    simp only [List.flatMap_cons, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    linarith [hi.estimate, ih hl]

theorem local_control {rest : List Inlet}
    (hc : ∀ e ∈ edges, Controlled T e)
    (hm : (vs.flatMap recv ++ rest).Perm (edges.flatMap outlets))
    (hf : ∀ i ∈ vs, Fan (recv i) (send i) (μ i)) {i : α} (hi : i ∈ vs) :
    μ i ≤ T ∧ ∀ e ∈ send i, Controlled T e := by
  refine (hf i hi).control fun x hx => ?_
  have h : x ∈ edges.flatMap outlets :=
    hm.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, hx⟩))
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp h
  simp [outlets] at hj
  rcases hj with rfl | rfl | rfl | rfl <;> exact hc _ he

/-- A trace records only points actually reached. Unused outlets and
    frozen edges are free to drop out. Each edge can be charged only once. -/
inductive Trace (μ : α → ℝ) : List Edge → List α → Prop
  | stop (es : List Edge) : Trace μ es []
  | step {es next : List Edge} {now later : List α}
      (recv : α → List Inlet) (send : α → List Edge) (unused : List Inlet)
      (matching : (now.flatMap recv ++ unused).Perm (es.flatMap outlets))
      (fan : ∀ i ∈ now, Fan (recv i) (send i) (μ i))
      (active : ∀ i ∈ now, 0 < μ i)
      (freezing : next.Sublist (now.flatMap send))
      (tail : Trace μ next later) :
      Trace μ es (now ++ later)

theorem Trace.bounds (tr : Trace μ edges vs) (hc : ∀ e ∈ edges, Controlled T e) :
    (vs.map fun i => μ i ^ 2).sum ≤ (edges.map debit).sum ∧
      ∀ i ∈ vs, 0 < μ i ∧ μ i ≤ T := by
  induction tr with
  | stop es =>
    exact ⟨by simpa using drop_nonneg debit debit_nonneg (List.nil_sublist es), by simp⟩
  | @step es next now later r s u hm hf hp hz _ ih =>
    have ho := fun i hi => local_control hc hm hf (i := i) hi
    have hc' : ∀ e ∈ next, Controlled T e := by
      intro e he
      obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp (hz.subset he)
      exact (ho i hi).2 e he
    obtain ⟨ht,hl⟩ := ih hc'
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.sum_append]
      exact (add_le_add le_rfl (ht.trans (drop_nonneg debit debit_nonneg hz))).trans
        ((bill_layer hf).trans (matched_payments hm))
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact ⟨hp i h, (ho i h).1⟩
      · exact hl i h

end
end CFMP7.Flow
