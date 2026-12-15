import Lean_Code.Foundations.Shared.Edges

/-! Strict angles by moving corner deficits across a face, preserving every
edge equation including all repeated occurrences of a quotient edge. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Realization CFMP7.Spec
open scoped Classical

variable {T : Type} (P : Pairing T)
abbrev Corner (T : Type) := T × Idx
abbrev Angles (T : Type) := SlotAt T → ℝ

inductive Along : Corner T → Corner T → Prop
  | face (t : T) (i j : Idx) (h : j ≠ i) :
      Along (t,j) (P.mate t i, P.label t i j)

def OneVertex : Prop := ∀ x y, Relation.EqvGen (Along P) x y

def touches (x : Corner T) (s : SlotAt T) : Prop :=
  x.1 = s.1 ∧ (x.2 = (Slot.endpoints s.2).1 ∨ x.2 = (Slot.endpoints s.2).2)

def edgeSlot (t : T) (i j : Idx) : SlotAt T := (t, Glue.index i j)

variable [Fintype T]

def star (x : Corner T) := Finset.univ.filter (touches x)

def impulse {A : Type} (x y : A) : ℝ := if y = x then 1 else 0

theorem impulse_sum {A : Type} (x : A) (S : Finset A) :
    ∑ y ∈ S, impulse x y = if x ∈ S then 1 else 0 := by
  by_cases hx : x ∈ S
  · rw [if_pos hx, Finset.sum_eq_single_of_mem x hx]
    · simp [impulse]
    · intro y _ h
      simp [impulse, h]
  · rw [if_neg hx]
    exact Finset.sum_eq_zero fun y hy => if_neg (by rintro rfl; contradiction)

def spike (t : T) (i j k : Idx) : Angles T :=
  impulse (edgeSlot t i j) + impulse (edgeSlot t i k) - impulse (edgeSlot t j k)

theorem spike_star (t : T) {i j k : Idx} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : Corner T) :
    ∑ s ∈ star x, spike t i j k s = 2 * impulse (t,i) x := by
  have ends : ∀ a b : Idx, a ≠ b → ∀ v : Idx,
      (v = (Slot.endpoints (Glue.index a b)).1 ∨ v = (Slot.endpoints (Glue.index a b)).2) ↔
      v = a ∨ v = b := by decide
  obtain ⟨u,v⟩ := x
  simp only [spike, Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, impulse_sum]
  simp [star, impulse, touches, edgeSlot, ends i j ij, ends i k ik, ends j k jk]
  grind

theorem impulse_edge {s s' : SlotAt T} (h : read P s = read P s') (e : Edge P) :
    ∑ u ∈ slots P e, impulse s u = ∑ u ∈ slots P e, impulse s' u := by
  rw [impulse_sum, impulse_sum]
  simp [slots, h]

def Transfer (x y : Corner T) : Prop :=
  ∃ d : Angles T, (∀ e, ∑ s ∈ slots P e, d s = 0) ∧
    ∀ z, ∑ s ∈ star z, d s = 2 * impulse x z - 2 * impulse y z

theorem transfer_face (t : T) (i j : Idx) (ji : j ≠ i) :
    Transfer P (t,j) (P.mate t i, P.label t i j) := by
  have others : ∀ i j : Idx, j ≠ i → ∃ k l : Idx,
      k ≠ i ∧ l ≠ i ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by decide
  obtain ⟨k,l,ki,li,jk,jl,kl⟩ := others i j ji
  let f := P.label t i
  refine ⟨spike t j k l - spike (P.mate t i) (f j) (f k) (f l), ?_, ?_⟩
  · intro e
    have mv (a b : Idx) (ai : a ≠ i) (bi : b ≠ i) (ab : a ≠ b) :
        ∑ s ∈ slots P e, impulse (edgeSlot t a b) s =
        ∑ s ∈ slots P e, impulse (edgeSlot (P.mate t i) (f a) (f b)) s :=
      impulse_edge P (Quot.sound (.face t i a b ai bi ab)) e
    simp only [spike, Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [mv j k ji ki jk, mv j l ji li jl, mv k l ki li kl, sub_self]
  · intro z
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [spike_star t jk jl kl, spike_star _ (f.injective.ne jk)
      (f.injective.ne jl) (f.injective.ne kl)]

theorem transfer {x y : Corner T} (h : Relation.EqvGen (Along P) x y) :
    Transfer P x y := by
  induction h with
  | rel x y h => cases h with | face t i j h => exact transfer_face P t i j h
  | refl x => exact ⟨0, by simp, by simp⟩
  | symm x y _ ih =>
    obtain ⟨d,hd,hz⟩ := ih
    exact ⟨-d, by simp [hd], by simp [hz]⟩
  | trans x y z _ _ h1 h2 =>
    obtain ⟨d,hd,hx⟩ := h1
    obtain ⟨d',hd',hz⟩ := h2
    exact ⟨d + d', by simp [Finset.sum_add_distrib,hd,hd'],
      by intro u; simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hz]; ring⟩

end CFMPA.Sharp
