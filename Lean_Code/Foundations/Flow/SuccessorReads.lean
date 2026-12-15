import Lean_Code.Foundations.Flow.SuccessorBills

/-! Child labels read the actual path. Local correctness only has
    to be checked at one parent gap and one positive choice at a time. -/
namespace CFMP7.Flow.Schedule
open Finset Ball
noncomputable section

variable {V : Type} {B : Batch V} {s : Schedule B} {n : ℕ} {D : Ball.Complex V}

namespace Successors

def Good (D : Ball.Complex V) (dst : Fin n → Fin 4 → V) (x y : V) :
    Option (Fin n) → Prop
  | none => rim D x y
  | some e => inner D x y ∧ ∀ k, face D x y (dst e k)

inductive Chain (D : Ball.Complex V) (dst : Fin n → Fin 4 → V) :
    V → V → List V → List (Option (Fin n)) → Prop
  | one {x y i} (h : Good D dst x y i) : Chain D dst x y [] [i]
  | cons {x y z i l g} (h : Good D dst x z i) (t : Chain D dst z y l g) :
      Chain D dst x y (z::l) (i::g)

variable {dst : Fin n → Fin 4 → V} {x y z : V}

theorem Chain.append {l r : List V} {g h : List (Option (Fin n))}
    (a : Chain D dst x z l g) (b : Chain D dst z y r h) :
    Chain D dst x y (l ++ z :: r) (g ++ h) := by
  induction a with
  | one ht => exact .cons ht b
  | cons ht _ ih => exact .cons ht (ih b)

theorem Chain.along {l : List V} {g : Fin (l.length+1) → Option (Fin s.n)}
    (a : Chain D s.dst x y l (List.ofFn g)) : s.Along D y x l g := by
  induction l generalizing x with
  | nil =>
    rw [List.ofFn_succ,List.ofFn_zero] at a
    cases a with
    | one h =>
      rw [Along]
      cases he : g 0 <;> simpa [he,Good] using h
  | cons z zs ih =>
    rw [List.ofFn_succ] at a
    cases a with
    | cons h ht =>
      rw [Along]
      refine ⟨?_,ih ht⟩
      cases he : g 0 <;> simpa [he,Good] using h

/-- Each gap admits a correct labelled replacement, independently of
    the choices at other gaps. -/
def Ready (D : Ball.Complex V) (dst : Fin n → Fin 4 → V) (y : V) :
    (x : V) → (l : List V) → (Fin (l.length+1) → Gap V) →
      (Fin (l.length+1) → Fin 4 → List (Option (Fin n))) → Prop
  | x, [], g, h => ∀ k, 0 < (g 0).share k → Chain D dst x y ((g 0).insert k) (h 0 k)
  | x, z::zs, g, h =>
    (∀ k, 0 < (g 0).share k → Chain D dst x z ((g 0).insert k) (h 0 k)) ∧
    Ready D dst y z zs (fun j => g j.succ) (fun j => h j.succ)

theorem Ready.expand {l : List V} {g : Fin (l.length+1) → Gap V}
    {h : Fin (l.length+1) → Fin 4 → List (Option (Fin n))}
    (a : Ready D dst y x l g h)
    (k : Fin (l.length+1) → Fin 4) (hk : ∀ j, 0 < (g j).share (k j)) :
    Chain D dst x y (insertAtGaps l (fun j => (g j).insert (k j)))
      (List.ofFn (fun j => h j (k j))).flatten := by
  induction l generalizing x with
  | nil =>
    rw [Ready] at a
    simpa [insertAtGaps,List.ofFn_succ] using a _ (hk 0)
  | cons z zs ih =>
    rw [Ready] at a
    rw [List.ofFn_succ,List.flatten_cons,insertAtGaps]
    exact (a.1 _ (hk 0)).append (ih a.2 (fun j => k j.succ) (fun j => hk j.succ))

theorem positive_child (s : Schedule B) (hw : ∀ p, 0 ≤ B.w p) (c : Child B.mid)
    (hc : 0 < s.next.w c) :
    0 < B.w c.1 ∧ ∀ j, 0 < (s.plan c.1 j).share (c.2 j) := by
  change 0 < B.w c.1 * ∏ j, (s.plan c.1 j).share (c.2 j) at hc
  constructor
  · exact (hw c.1).lt_of_ne fun he => by rw [← he,zero_mul] at hc; exact lt_irrefl _ hc
  intro j
  apply ((s.plan c.1 j).nonneg (c.2 j)).lt_of_ne
  intro he
  rw [prod_eq_zero (mem_univ j) he.symm,mul_zero] at hc
  exact lt_irrefl _ hc

variable (u : s.Successors n)

theorem reads {a : B.Path → V × V} (row : Fin n → Row)
    (hw : ∀ p, 0 ≤ B.w p)
    (h : ∀ p, 0 < B.w p →
      Ready D dst (a p).2 (a p).1 (B.mid p) (s.plan p) (u.word p)) :
    (u.next row dst).Reads D (fun c => a c.1) := by
  intro c hc
  obtain ⟨hp,hk⟩ := positive_child s hw c hc
  apply Chain.along
  change Chain D dst (a c.1).1 (a c.1).2 (s.next.mid c) (List.ofFn (u.read c))
  rw [u.read_order]
  exact (h c.1 hp).expand c.2 hk

end Successors
end
end CFMP7.Flow.Schedule
