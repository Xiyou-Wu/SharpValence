import Lean_Code.Foundations.Flow.PortMatching
import Mathlib.Data.List.OfFn

/-! Child gaps are labelled in path order, with two labels for a split
    and one frozen label otherwise. Opposite traversals of an edge use
    opposite orders but pay the same two masses. -/
namespace CFMP7.Flow.Schedule
open Finset
noncomputable section

variable {V : Type} {B : Batch V} {s : Schedule B} {n : ℕ}

structure Successors (s : Schedule B) (n : ℕ) where
  flip : ∀ p : B.Path, Fin ((B.mid p).length + 1) → Bool
  toEdge : Fin s.n → Fin 4 → Bool → Option (Fin n)

namespace Successors
variable (u : s.Successors n)

def word (p : B.Path) (j : Fin ((B.mid p).length+1)) (k : Fin 4) :=
  match s.read p j with
  | none => [none]
  | some e => [u.toEdge e k (u.flip p j),u.toEdge e k (!u.flip p j)]

def words (c : Child B.mid) :=
  (List.ofFn (fun j => u.word c.1 j (c.2 j))).flatten

theorem word_length (p : B.Path) (j : Fin ((B.mid p).length+1)) (k : Fin 4) :
    (u.word p j k).length = ((s.plan p j).insert k).length + 1 := by
  unfold word plan sharedPlan
  cases s.read p j <;> rfl

private theorem inserted_length (l : List V) (g : Fin (l.length+1) → List V) :
    (insertAtGaps l g).length + 1 = ∑ j, ((g j).length + 1) := by
  induction l with
  | nil => simp [insertAtGaps]
  | cons x xs ih =>
    rw [insertAtGaps,List.length_append,Fin.sum_univ_succ]
    simp only [List.length_cons]
    have := ih (fun i => g i.succ)
    omega

theorem words_length (c : Child B.mid) :
    (u.words c).length = (s.next.mid c).length + 1 := by
  change (u.words c).length =
    (insertAtGaps (B.mid c.1) (fun j => (s.plan c.1 j).insert (c.2 j))).length + 1
  rw [inserted_length,words,List.length_flatten,List.map_ofFn,Fin.sum_ofFn]
  exact sum_congr rfl fun j _ => u.word_length c.1 j (c.2 j)

def read (c : Child B.mid) (j : Fin ((s.next.mid c).length+1)) :=
  (u.words c).get (Fin.cast (u.words_length c).symm j)

theorem read_order (c : Child B.mid) : List.ofFn (u.read c) = u.words c := by
  exact (List.ofFn_congr (u.words_length c) (u.words c).get).symm.trans (List.ofFn_get _)

private theorem flat_eval {m : ℕ} (f : Fin m → List (Option (Fin n))) (F : Option (Fin n) → ℝ) :
    ((List.ofFn f).flatten.map F).sum = ∑ j, ((f j).map F).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.map_append,List.sum_append,Fin.sum_univ_succ,ih]

theorem evaluate (F : Option (Fin n) → ℝ) (c : Child B.mid) :
    ∑ j, F (u.read c j) = ∑ j, ((u.word c.1 j (c.2 j)).map F).sum := by
  rw [← Fin.sum_ofFn,List.ofFn_comp',read_order,words]
  exact flat_eval _ _

def both (F : Option (Fin n) → ℝ) (e : Fin s.n) (k : Fin 4) :=
  F (u.toEdge e k false) + F (u.toEdge e k true)

theorem per_gap (F : Option (Fin n) → ℝ) (hF : F none = 0)
    (p : B.Path) (j : Fin ((B.mid p).length+1)) :
    B.w p * (∑ k, (s.plan p j).share k * ((u.word p j k).map F).sum) =
      ∑ e, (if s.read p j = some e then B.w p else 0) *
        (∑ k, fraction (s.row e) k * u.both F e k) := by
  unfold word plan sharedPlan
  cases he : s.read p j with
  | none => simp [hF]
  | some e =>
    cases hf : u.flip p j <;> simp [Gap.share,both,ite_mul,add_comm]

theorem per_path (F : Option (Fin n) → ℝ) (hF : F none = 0) (p : B.Path) :
    ∑ a : Fin ((B.mid p).length+1) → Fin 4,
      s.next.w ⟨p,a⟩ * (∑ j, F (u.read ⟨p,a⟩ j)) =
      ∑ j, ∑ e, (if s.read p j = some e then B.w p else 0) *
        (∑ k, fraction (s.row e) k * u.both F e k) := by
  simp_rw [u.evaluate,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h := marginal (fun i => (s.plan p i).share) (B.w p)
    (fun i => (s.plan p i).total) (fun i k => ((u.word p i k).map F).sum) j
  simpa only [Finset.mul_sum] using h.trans (u.per_gap F hF p j)

theorem total (F : Option (Fin n) → ℝ) (hF : F none = 0) :
    ∑ c : Child B.mid, s.next.w c * (∑ j, F (u.read c j)) =
    ∑ e, edgeMass B.mid B.w s.read e *
      (∑ k, fraction (s.row e) k * u.both F e k) := by
  rw [Fintype.sum_sigma]
  simp_rw [u.per_path F hF,edgeMass,Finset.sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def indicator (b : Fin n) (i : Option (Fin n)) : ℝ := if i = some b then 1 else 0

/-- All active successors, including merges, are charged by their
    physical inlets. A frozen child edge contributes nothing. -/
theorem mass (b : Fin n) :
    edgeMass s.next.mid s.next.w u.read b =
      ∑ p : s.Port, value (s.inlet p) * u.both (indicator b) p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  simpa only [edgeMass,indicator,Finset.mul_sum,mul_ite,mul_one,mul_zero,
    value,inlet,bill,mul_assoc] using u.total (indicator b) (by simp [indicator])

def next (row : Fin n → Row) (dst : Fin n → Fin 4 → V) : Schedule s.next :=
  ⟨n,u.read,row,dst⟩

end Successors
end
end CFMP7.Flow.Schedule
