import Lean_Code.Proofs.Descent.LocalPotential
import Lean_Code.Proofs.Cover.Near

/-! Side pairings in the truncation surface. An occurrence (t,i,j)
stands for the corner pointed from i toward j, or for the opposite side
of that triangle. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMPA.Descent.Germ
open scoped Classical

abbrev Triangle (T : Type) := T × Idx
abbrev Occ (T : Type) := Σ a : Triangle T, {j : Idx // j ≠ a.2}

variable {T : Type} (P : Pairing T)

def mark (t : T) (i j : Idx) (ne : j ≠ i) : Occ T := ⟨(t,i),j,ne⟩

def across (t : T) (i l j : Idx) (ne : j ≠ i) : Occ T :=
  mark (P.mate t l) (P.label t l i) (P.label t l j) ((P.label t l).injective.ne ne)

def mate (s : Occ T) : Occ T := across P s.1.1 s.1.2 s.2.val s.2.val s.2.property

theorem mark_ext {t u : T} {i j k l : Idx} {n : j ≠ i} {m : l ≠ k}
    (ht : t = u) (hi : i = k) (hj : j = l) : mark t i j n = mark u k l m := by
  subst u k l
  rfl

theorem across_twice (t : T) (i l j : Idx) (ne : j ≠ i) :
    across P (P.mate t l) (P.label t l i) (P.label t l l) (P.label t l j)
      ((P.label t l).injective.ne ne) = mark t i j ne := by
  apply mark_ext (P.reverse t l)
  · rw [P.invLabel]; simp
  · rw [P.invLabel]; simp

theorem mate_twice (s : Occ T) : mate P (mate P s) = s := by
  obtain ⟨⟨t,i⟩,j,ne⟩ := s
  exact across_twice P t i j j ne

theorem mate_ne (s : Occ T) : mate P s ≠ s := by
  obtain ⟨⟨t,i⟩,j,ne⟩ := s
  intro e
  rcases P.free t j with h|h
  · exact h (congrArg (fun u : Occ T => u.1.1) e)
  · exact h (congrArg (fun u : Occ T => u.2.val) e)

def Conn : Prop :=
  ∀ f : Triangle T → F,
    (∀ (t : T) (i l : Idx), l ≠ i → f (t,i) = f (P.mate t l,P.label t l i)) →
      ∀ u v, f u = f v

def Valid (c : Occ T → F) : Prop :=
  ∀ (t : T) (i l : Idx), l ≠ i → ∀ (j k : Idx) (hj : j ≠ i) (hk : k ≠ i),
    j ≠ l → k ≠ l → c (mark t i j hj) - c (across P t i l j hj) =
      c (mark t i k hk) - c (across P t i l k hk)

def AtVertex (c : Occ T → F) : Prop :=
  ∀ (t : T) (i l : Idx), l ≠ i → ∀ (j : Idx) (hj : j ≠ i), j ≠ l →
    c (mark t i j hj) = c (across P t i l j hj)

def Gauge (c d : Occ T → F) : Prop :=
  ∃ a : Triangle T → F, AtVertex P (fun s => c s - d s - a s.1)

theorem occ_card [Fintype T] : Fintype.card (Occ T) = 12 * Fintype.card T := by
  have hc : ∀ i : Fin 4, Fintype.card {j : Fin 4 // j ≠ i} = 3 := by decide
  rw [Fintype.card_sigma]
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    smul_eq_mul,Triangle]
  ring

end CFMPA.Descent.Link
