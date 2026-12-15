import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation

/-! R1 lines 41–64 and 269–283. Abstract new vertices are disjoint tags,
including one point per old face, not one per incident edge. -/
namespace CFMP7.Combinatorics.Layer

def privateCount (d j : ℕ) := d - j - 3

theorem private2 {d : ℕ} (h : 7 ≤ d) : 2 ≤ privateCount d 2 := by
  unfold privateCount
  omega

theorem private3 {d : ℕ} (h : 7 ≤ d) : 1 ≤ privateCount d 3 := by
  unfold privateCount
  omega

theorem eligible {d j : ℕ} (h : 7 ≤ d) (hj : j ≤ 3) : max 7 (j+4) ≤ d := by omega

theorem fill {d j : ℕ} (h : max 7 (j+4) ≤ d) :
    1 ≤ privateCount d j ∧ j + 2 + (privateCount d j + 1) = d := by
  unfold privateCount
  omega

/-- At least one endpoint of every new segment is private. The endpoints
0 and n+1 are face tips; 1,…,n are the private positions. -/
def IsPrivate (n i : ℕ) := 0 < i ∧ i ≤ n

theorem segment {n : ℕ} (hn : 1 ≤ n) (i : Fin (n+1)) :
    IsPrivate n i.val ∨ IsPrivate n (i.val+1) := by
  unfold IsPrivate
  omega

theorem twoNearest {d : ℕ} (h : 7 ≤ d) :
    let n := privateCount d 2
    1 ≠ n ∧ IsPrivate n 1 ∧ IsPrivate n 2 ∧ IsPrivate n (n-1) ∧ IsPrivate n n := by
  have := private2 h
  simp only [IsPrivate]
  omega

variable {V F E : Type}

/-- Private positions start at 0 here. Face tips are shared by all
chains incident to the face in the same layer. -/
abbrev Vert (V F : Type) (n : E → ℕ) := V ⊕ (F ⊕ (Σ e : E, Fin (n e)))

def old (n : E → ℕ) (v : V) : Vert V F n := .inl v
def tip (n : E → ℕ) (f : F) : Vert V F n := .inr (.inl f)
def pt (n : E → ℕ) (e : E) (i : Fin (n e)) : Vert V F n := .inr (.inr ⟨e,i⟩)

theorem pt_not_old (n : E → ℕ) (e : E) (i : Fin (n e)) (v : V) :
    pt (F := F) n e i ≠ old n v := by simp [pt,old]

theorem pt_not_tip (n : E → ℕ) (e : E) (i : Fin (n e)) (f : F) :
    pt (V := V) n e i ≠ tip n f := by simp [pt,tip]

theorem pt_unique (n : E → ℕ) {e e' : E} (i : Fin (n e)) (j : Fin (n e')) :
    pt (V := V) (F := F) n e i = pt n e' j ↔ e = e' ∧ i.val = j.val := by
  constructor
  · intro h
    have eEq := congrArg (fun z : Σ e, Fin (n e) => z.1)
      (Sum.inr.inj (Sum.inr.inj h))
    change e = e' at eEq
    subst e'
    simp [pt] at h
    exact ⟨rfl, congrArg Fin.val h⟩
  · rintro ⟨rfl,h⟩
    rw [Fin.ext h]

/-- The old vertices of D already used in positive-weight replacements.
An auxiliary vertex outside D cannot be counted: V is the original vertex
type, and the rank counts only consumed members of V. -/


theorem finite_stop {S : Type} [Fintype V] (used : S → Finset V) (step : S → S → Prop)
    (fresh : ∀ s t, step s t → used s ⊂ used t) (s : S) :
    ∃ t, Relation.ReflTransGen step s t ∧ ¬ ∃ u, step t u := by
  classical
  by_cases h : ∃ t, step s t
  · obtain ⟨t, ht⟩ := h
    obtain ⟨u, hsu, hu⟩ := finite_stop used step fresh t
    exact ⟨u, hsu.head ht, hu⟩
  · exact ⟨s, .refl, h⟩
termination_by Fintype.card V - (used s).card
decreasing_by
  have := Finset.card_lt_card (fresh s t ht)
  have := Finset.card_le_univ (used t)
  omega

/-- For either outer chain, take the three interior indices 1,2,3 in
addition to both ends. This works even for valence seven. -/
def chosen {n : ℕ} (hn : 5 ≤ n) (i : Fin 5) : Fin n :=
  ⟨if i.val = 4 then n-1 else i.val, by split <;> omega⟩

theorem chosen_injective {n : ℕ} (hn : 5 ≤ n) : Function.Injective (chosen hn) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [chosen] at e
  apply Fin.ext
  split_ifs at e <;> omega

theorem outer {d : ℕ} (h : 7 ≤ d) :
    ∃ f : Fin 5 → Fin (d-2), Function.Injective f ∧ (f 0).val = 0 ∧ (f 4).val = d-3 :=
  ⟨chosen (by omega), chosen_injective _, rfl, rfl⟩

end CFMP7.Combinatorics.Layer

