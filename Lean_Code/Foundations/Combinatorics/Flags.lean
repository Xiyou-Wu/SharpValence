import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases

/-! Ported from CFMP8/phase8/CFMP8/Flags.lean and the walk definitions from
Links.lean. No uniform bound on the degrees is needed. -/
namespace CFMP7.Links
variable {Flag : Type*}

/-- Walking from an entrance crosses the other end of the marked interval. -/
def walk (B G : Flag → Flag) (z : Flag) : ℕ → Flag
  | 0 => z
  | i+1 => G (B (walk B G z i))

/-- All flags in the orbit read the same edge (and hence the same weight). -/
lemma walk_constant {E : Type*} (B G : Flag → Flag) (e : Flag → E)
    (b : ∀ f, e (B f) = e f) (c : ∀ f, e (G f) = e f)
    (z : Flag) (i : ℕ) : e (walk B G z i) = e z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk, c, b, ih]
end CFMP7.Links


/-! Marked oriented faces of tetrahedra. A face is indexed by the vertex
    opposite to it, and its three positions by their initial vertices in the
    induced boundary orientation. The same block may occur on both sides. -/
namespace CFMP7.Flags

abbrev Face (Block : Type*) := Block × Fin 4
abbrev Flag (Block : Type*) := Face Block × Fin 3
abbrev Local := Fin 4 × Fin 3

def next (i : Fin 3) : Fin 3 := i + 1
def prev (i : Fin 3) : Fin 3 := i + 2
theorem next_prev : ∀ i, next (prev i) = i := by decide
theorem prev_next : ∀ i, prev (next i) = i := by decide

/-- Each row lists the three oriented corners of a face. -/
def vertex (q : Local) : Fin 4 :=
  ![![1,3,2], ![0,2,3], ![0,3,1], ![0,1,2]] q.1 q.2

def turn (q : Local) : Local := (q.1, next q.2)
def back (q : Local) : Local := (q.1, prev q.2)

/-- The four entries are the oriented endpoints, third vertex and opposite. -/
def vertices (q : Local) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (vertex q, vertex (turn q), vertex (back q), q.1)

/-- The other face of the marked edge is determined by reversing both pairs. -/
def other (q : Local) : Local :=
  ![![(2,1),(1,1),(3,1)], ![(3,2),(0,1),(2,0)],
    ![(1,2),(0,0),(3,0)], ![(2,2),(0,2),(1,0)]] q.1 q.2

theorem other_vertices : ∀ q : Local,
    vertices (other q) = (vertex (turn q), vertex q, q.1, vertex (back q)) := by
  decide

theorem other_twice : ∀ q : Local, other (other q) = q := by decide
theorem other_changes_face : ∀ q : Local, (other q).1 ≠ q.1 := by decide
theorem turn_other_turn : ∀ q : Local,
    turn (other (turn q)) = other (back (other q)) := by decide
theorem back_other_back : ∀ q : Local,
    back (other (back q)) = other (turn (other q)) := by decide

/-- A face pairing assigns an arbitrary vertex identification reversing the
    cyclic orders, with the inverse identification on the opposite side. -/
structure Pairing (Block : Type*) where
  mate : Face Block → Face Block
  twice : Function.Involutive mate
  different : ∀ f, mate f ≠ f
  perm : Face Block → (Fin 3 ≃ Fin 3)
  inverse : ∀ f i, perm (mate f) (perm f i) = i
  reverses : ∀ f i, perm f (next i) = prev (perm f i)

variable {Block : Type*}

def localOf (h : Flag Block) : Local := (h.1.2, h.2)
def liftAt (b : Block) (q : Local) : Flag Block := ((b, q.1), q.2)

def B (h : Flag Block) : Flag Block := liftAt h.1.1 (other (localOf h))
def Y (h : Flag Block) : Flag Block := (h.1, next h.2)
def Z (h : Flag Block) : Flag Block := (h.1, prev h.2)
/-- The far side orients the identified edge in the opposite direction.
    The initial vertex there is the image of the terminal vertex here. -/
def G (P : Pairing Block) (h : Flag Block) : Flag Block :=
  (P.mate h.1, P.perm h.1 (next h.2))

theorem B_involutive : Function.Involutive (B (Block := Block)) := by
  rintro ⟨⟨b, f⟩, i⟩
  change liftAt b (other (other (f,i))) = _
  rw [other_twice]
  rfl

theorem YZ (h : Flag Block) : Y (Z h) = h := by simp [Y, Z, next_prev]
theorem ZY (h : Flag Block) : Z (Y h) = h := by simp [Y, Z, prev_next]
theorem YY (h : Flag Block) : Y (Y h) = Z h := by
  have t : ∀ i, next (next i) = prev i := by decide
  simp [Y, Z, t]

theorem YBY (h : Flag Block) : Y (B (Y h)) = B (Z (B h)) := by
  change liftAt h.1.1 (turn (other (turn (localOf h)))) =
    liftAt h.1.1 (other (back (other (localOf h))))
  rw [turn_other_turn]

theorem ZBZ (h : Flag Block) : Z (B (Z h)) = B (Y (B h)) := by
  change liftAt h.1.1 (back (other (back (localOf h)))) =
    liftAt h.1.1 (other (turn (other (localOf h))))
  rw [back_other_back]

/-- Images of the two vertices of the same geometric edge. -/
theorem G_ends (P : Pairing Block) (h : Flag Block) :
    (G P h).2 = P.perm h.1 (next h.2) ∧ next (G P h).2 = P.perm h.1 h.2 := by
  exact ⟨rfl, by simp [G, P.reverses, next_prev]⟩

theorem G_involutive (P : Pairing Block) : Function.Involutive (G P) := by
  intro h
  change (P.mate (P.mate h.1), P.perm (P.mate h.1) (next (G P h).2)) = h
  rw [(G_ends P h).2, P.inverse, P.twice h.1]

theorem GY (P : Pairing Block) (h : Flag Block) : G P (Y h) = Z (G P h) := by
  simp [G, Y, Z, P.reverses]

theorem GZ (P : Pairing Block) (h : Flag Block) : G P (Z h) = Y (G P h) := by
  simp [G, Y, Z, P.reverses, next_prev]

end CFMP7.Flags


namespace CFMP7.Flags
open CFMP7.Links Finset
variable {Block E : Type*}

abbrev Pos (Block : Type*) := Block × Fin 6
/-- Order 01, 02, 03, 12, 13, 23. -/
def slot (q : Local) : Fin 6 :=
  ![![4,5,3], ![1,5,2], ![2,4,0], ![0,3,1]] q.1 q.2
def pick (i : Fin 6) : Local :=
  ![(3,0),(1,0),(2,0),(3,1),(0,0),(1,1)] i
def mark (p : Pos Block) : Flag Block := liftAt p.1 (pick p.2)
def position (h : Flag Block) : Pos Block := (h.1.1, slot (localOf h))

theorem mark_position (h : Flag Block) : mark (position h) = h ∨ mark (position h) = B h := by
  have t : ∀ q : Local, pick (slot q) = q ∨ pick (slot q) = other q := by decide
  change liftAt h.1.1 (pick (slot (localOf h))) = _ ∨ liftAt h.1.1 (pick (slot (localOf h))) = _
  rcases t (localOf h) with e | e
  · left; rw [e]; rfl
  · right; rw [e]; rfl

theorem position_mark (p : Pos Block) : position (mark p) = p := by
  have t : ∀ i, slot (pick i) = i := by decide
  change (p.1, slot (pick p.2)) = p
  rw [t]

theorem position_B (h : Flag Block) : position (B h) = position h := by
  have t : ∀ q, slot (other q) = slot q := by decide
  change (h.1.1, slot (other (localOf h))) = _
  rw [t]; rfl

theorem position_fiber {h k : Flag Block} (eq : position h = position k) :
    h = k ∨ B h = k := by
  have e := congrArg mark eq
  rcases mark_position h with p | p <;> rcases mark_position k with q | q <;>
    rw [p, q] at e
  · exact Or.inl e
  · exact Or.inr ((congrArg B e).trans (B_involutive k))
  · exact Or.inr e
  · exact Or.inl (B_involutive.injective e)

inductive Linked (P : Pairing Block) (h : Flag Block) : Flag Block → Prop
  | start : Linked P h h
  | flip {k} : Linked P h k → Linked P h (B k)
  | cross {k} : Linked P h k → Linked P h (G P k)

/-- Edge labels are exactly the components under reversing and gluing. -/
structure Connected (P : Pairing Block) (e : Flag Block → E) : Prop where
  b : ∀ h, e (B h) = e h
  g : ∀ h, e (G P h) = e h
  reach : ∀ h k, e k = e h → Linked P h k

section Fibers
variable [Fintype Block] [DecidableEq E]

def fiber (e : Flag Block → E) (x : E) : Finset (Pos Block) :=
  univ.filter (fun p => e (mark p) = x)
def degree (e : Flag Block → E) (x : E) : ℕ := (fiber e x).card
noncomputable def total (e : Flag Block → E) (θ : Flag Block → ℝ) (x : E) : ℝ :=
  ∑ p ∈ fiber e x, θ (mark p)

end Fibers
variable (P : Pairing Block)
def step (h : Flag Block) := G P (B h)
noncomputable def period (h : Flag Block) := Function.minimalPeriod (step P) h

lemma walk_eq (z : Flag Block) (i : ℕ) :
    walk B (G P) z i = (step P)^[i] z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk, ih, Function.iterate_succ_apply']; rfl

lemma step_inj : Function.Injective (step P) :=
  (G_involutive P).injective.comp B_involutive.injective

lemma period_pos [Fintype Block] (z : Flag Block) : 0 < period P z :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((step_inj P).mem_periodicPts z)

lemma period_walk (z : Flag Block) : walk B (G P) z (period P z) = z := by
  rw [walk_eq]
  exact Function.isPeriodicPt_minimalPeriod (step P) z

lemma walk_add (z : Flag Block) (i j : ℕ) :
    walk B (G P) z (i+j) = walk B (G P) (walk B (G P) z i) j := by
  simp only [walk_eq]
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma B_ne (z : Flag Block) : B z ≠ z := by
  intro eq
  exact other_changes_face (localOf z) (congrArg (fun t : Flag Block => t.1.2) eq)

lemma G_ne (z : Flag Block) : G P z ≠ z := by
  intro eq
  exact P.different z.1 (congrArg Prod.fst eq)

/-- A forward traversal never enters the same marked interval backwards.
    A putative reversed subwalk with two or more steps can be shortened at
    both ends. The final zero or one step would fix a flag under B or G. -/
lemma no_reverse (n : ℕ) (z : Flag Block) : walk B (G P) z n ≠ B z := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    match n with
    | 0 => exact (B_ne z).symm
    | 1 => exact G_ne P (B z)
    | k+2 =>
      intro eq
      rw [show k+2 = 1+k+1 by omega, walk, walk_add P z 1 k] at eq
      have hh := congrArg B (congrArg (G P) eq)
      rw [G_involutive P _, B_involutive _] at hh
      exact ih k (by omega) (G P (B z)) hh

lemma walk_lt_ne (z : Flag Block) (i j : ℕ) (lt : i < j) (hj : j < period P z) :
    position (walk B (G P) z i) ≠ position (walk B (G P) z j) := by
  intro eq
  rcases position_fiber eq with eq | eq
  · rw [walk_eq, walk_eq] at eq
    have tt : Function.IsPeriodicPt (step P) (j-i) z := by
      apply (step_inj P).iterate i
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le]
      exact eq.symm
    exact (not_le_of_gt (show j-i < period P z by omega))
      (tt.minimalPeriod_le (by omega))
  · apply no_reverse P (j-i) (walk B (G P) z i)
    rw [← walk_add, Nat.add_sub_of_le lt.le]
    exact eq.symm

lemma walk_inj (z : Flag Block) :
    Set.InjOn (fun i => position (walk B (G P) z i)) ↑(range (period P z)) := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with l | e | l
  · exact (walk_lt_ne P z i j l (mem_range.mp hj) eq).elim
  · exact e
  · exact (walk_lt_ne P z j i l (mem_range.mp hi) eq.symm).elim

variable [Fintype Block]

lemma walk_pred (z : Flag Block) (i : ℕ) :
    ∃ j, walk B (G P) z (j+1) = walk B (G P) z i := by
  cases i with
  | zero =>
    refine ⟨period P z - 1, ?_⟩
    rw [Nat.sub_add_cancel (period_pos P z)]
    exact period_walk P z
  | succ i => exact ⟨i,rfl⟩

lemma walk_reaches {z h : Flag Block} (r : Linked P z h) :
    ∃ i, walk B (G P) z i = h ∨ walk B (G P) z i = B h := by
  induction r with
  | start => exact ⟨0,Or.inl rfl⟩
  | @flip h _ ih =>
    obtain ⟨i, e | e⟩ := ih
    · exact ⟨i, Or.inr (e.trans (B_involutive h).symm)⟩
    · exact ⟨i, Or.inl e⟩
  | @cross h _ ih =>
    obtain ⟨i, e | e⟩ := ih
    · obtain ⟨j,hj⟩ := walk_pred P z i
      rw [walk, e] at hj
      have hh := congrArg B (congrArg (G P) hj)
      rw [G_involutive P _, B_involutive _] at hh
      exact ⟨j, Or.inr hh⟩
    · refine ⟨i+1, Or.inl ?_⟩
      rw [walk, e, B_involutive]

variable [DecidableEq E]
variable (e : Flag Block → E)

open scoped Classical in
theorem fiber_image (he : Connected P e) (h : Flag Block) :
    fiber e (e h) = (range (period P h)).image (fun i => position (walk B (G P) h i)) := by
  classical
  ext p
  simp only [fiber, mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := walk_reaches P (he.reach h _ hp)
    refine ⟨i % period P h, Nat.mod_lt _ (period_pos P h), ?_⟩
    have ti : walk B (G P) h (i % period P h) = walk B (G P) h i := by
      rw [walk_eq, walk_eq]
      exact Function.iterate_mod_minimalPeriod_eq
    rw [ti]
    rcases hi with q | q
    · rw [q, position_mark]
    · rw [q, position_B, position_mark]
  · rintro ⟨i,_,rfl⟩
    have et := walk_constant B (G P) e he.b he.g h i
    rcases mark_position (walk B (G P) h i) with t | t
    · rw [t, et]
    · rw [t, he.b, et]

theorem degree_eq_period (he : Connected P e) (h : Flag Block) :
    degree e (e h) = period P h := by
  classical
  rw [degree, fiber_image P e he, card_image_iff.mpr (walk_inj P h), card_range]

theorem walk_closed (he : Connected P e) (h : Flag Block) :
    walk B (G P) h (degree e (e h)) = h := by
  rw [degree_eq_period P e he]
  exact period_walk P h

theorem total_eq_walk (he : Connected P e) (θ : Flag Block → ℝ)
    (same : ∀ h, θ (B h) = θ h) (h : Flag Block) :
    total e θ (e h) = ∑ i ∈ range (degree e (e h)), θ (walk B (G P) h i) := by
  classical
  rw [total, fiber_image P e he, sum_image (walk_inj P h), degree_eq_period P e he]
  apply sum_congr rfl
  intro i _
  rcases mark_position (walk B (G P) h i) with t | t
  · rw [t]
  · rw [t, same]

end CFMP7.Flags


namespace CFMP7.Flags
variable {Block : Type*} (P : Pairing Block)

lemma chain_join {x y z : Flag Block} (p : Linked P x y) (q : Linked P y z) :
    Linked P x z := by
  induction q with
  | start => exact p
  | flip _ ih => exact .flip ih
  | cross _ ih => exact .cross ih

lemma chain_back {x y : Flag Block} (p : Linked P x y) : Linked P y x := by
  induction p with
  | start => exact .start
  | @flip h _ ih =>
    apply chain_join P _ ih
    simpa only [B_involutive h] using
      (Linked.flip Linked.start : Linked P (B h) (B (B h)))
  | @cross h _ ih =>
    apply chain_join P _ ih
    simpa only [G_involutive P h] using
      (Linked.cross Linked.start : Linked P (G P h) (G P (G P h)))

/-- The two generators forget the direction of a local interval and
    identify corresponding edges across each paired face. -/
def edgeRelation : Setoid (Flag Block) where
  r := Linked P
  iseqv := ⟨fun _ => Linked.start, chain_back P, chain_join P⟩

abbrev Edge := Quotient (edgeRelation P)
def edge (h : Flag Block) : Edge P := Quotient.mk (edgeRelation P) h

theorem edge_connected : Connected P (edge P) where
  b h := (Quotient.sound (s := edgeRelation P) (Linked.flip Linked.start :
      Linked P h (B h))).symm
  g h := (Quotient.sound (s := edgeRelation P) (Linked.cross Linked.start :
      Linked P h (G P h))).symm
  reach _ _ eq := Quotient.exact eq.symm

theorem edge_onto : Function.Surjective (edge P) := by
  intro x
  exact Quotient.exists_rep x

noncomputable def edgeFintype [Fintype Block] : Fintype (Edge P) := by
  classical
  exact Fintype.ofSurjective (edge P) (edge_onto P)

end CFMP7.Flags

