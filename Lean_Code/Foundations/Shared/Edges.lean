import Lean_Code.Foundations.Shared.Glue

/-! Edges before any choice of orientation, without repeated-read restrictions. -/
noncomputable section
namespace CFMP7.Spec
open Realization
open scoped Classical
variable {T : Type} (P : Pairing T)

/-- A consistent choice of local numberings, quantified rather than selected as data. -/
def Orientable : Prop :=
  ∃ (Q : Flags.Pairing T) (σ : T → Equiv.Perm Idx),
    ∀ t i, (Glue.pairing Q).mate t (σ t i) = P.mate t i ∧
      ∀ j, (Glue.pairing Q).label t (σ t i) (σ t j) = σ (P.mate t i) (P.label t i j)

theorem oriented_input (Q : Flags.Pairing T) : Orientable (Glue.pairing Q) :=
  ⟨Q, fun _ => Equiv.refl _, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

abbrev SlotAt (T : Type) := T × Fin 6

inductive Across : SlotAt T → SlotAt T → Prop
  | face (t : T) (i j k : Idx) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) :
      Across (t, Glue.index j k)
        (P.mate t i, Glue.index (P.label t i j) (P.label t i k))

abbrev Edge := Quot (Across P)
def read (s : SlotAt T) : Edge P := Quot.mk _ s

def edgeMap : EdgeMap P (Edge P) where
  read t i j := read P (t, Glue.index i j)
  symm t i j := by rw [Glue.index_symm]
  across t i j k ji ki jk := Quot.sound (.face t i j k ji ki jk)

theorem onto : Function.Surjective (read P) := by
  intro x
  induction x using Quot.inductionOn with
  | _ s => exact ⟨s,rfl⟩

def localSix (X : Edge P → ℝ) (s : SlotAt T) (i : Fin 6) : ℝ :=
  X (read P (s.1, Slot.perm (Flags.pick s.2) i))

def dihedral (X : Edge P → ℝ) (s : SlotAt T) : ℝ :=
  let v := localSix P X s
  CFMP7.Gram.angle (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

variable [Fintype T]

def slots (e : Edge P) := Finset.univ.filter fun s => read P s = e
def degree (e : Edge P) := (slots P e).card
def Seven : Prop := ∀ e, 7 ≤ degree P e

structure Closed (X : Edge P → ℝ) : Prop where
  pos : ∀ e, 1 < X e
  ordinary : ∀ t, Ordinary (gramOf (edgeMap P) X pos t)
  angles : ∀ s, dihedral P X s ∈ Set.Ioo 0 Real.pi
  turns : ∀ e, (∑ s ∈ slots P e, dihedral P X s) = 2 * Real.pi

/-- All base slots in the same fibre have exactly the stated degree. -/
theorem degree_pos (e : Edge P) : 0 < degree P e := by
  obtain ⟨s, rfl⟩ := onto P e
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

end CFMP7.Spec
