import Lean_Code.Proofs.Family.Vertex
import Lean_Code.Proofs.Bridge

/-! R2 §11, the orientable geometric family and its local valences. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 Spec
variable {n : ℕ} [NeZero n] (w : Word n)

theorem tet_card : Fintype.card (Tet n) = 3*n := by
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fin,Nat.mul_comm]

theorem realization (hn : 2 ≤ n) : ∃ L, Geometry (pairing w) L :=
  orientable_exists (pairing w) (orientable w) (seven w hn)

def valence (t : Tet n) (j : Fin 6) : ℕ :=
  degree (pairing w) (read (pairing w) (t,j))

theorem valence_formula (t : Tet n) (j : Fin 6) :
    valence w t j = (if short (w t.1) t.2 j then 5 else 13) * n := by
  rcases t with ⟨i,t⟩
  rw [valence,read_formula,degree_eq]

def swapAB : Fin 3 → Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 1, Equiv.swap 0 4, (Equiv.swap 0 2).trans (Equiv.swap 1 3)]

theorem valence_matching (v : Word n) (t : Tet n) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ j, valence w t j = valence v t (σ j) := by
  have H : ∀ a b t j, short a t j = short b t ((if a = b then Equiv.refl _ else swapAB t) j) :=
    by decide
  refine ⟨if w t.1 = v t.1 then Equiv.refl _ else swapAB t.2, fun j => ?_⟩
  rw [valence_formula,valence_formula,H (w t.1) (v t.1)]

def smallSlots (t : Tet n) : Finset (Fin 6) := Finset.univ.filter (fun j => valence w t j = 5*n)

theorem smallSlots_eq (t : Tet n) :
    smallSlots w t = Finset.univ.filter (fun j => short (w t.1) t.2 j) := by
  apply Finset.filter_congr
  intro j _
  rw [valence_formula]
  have h := NeZero.ne n
  cases short (w t.1) t.2 j <;> simp
  omega

theorem smallSlots_card (t : Tet n) : (smallSlots w t).card = if t.2 = 0 then 1 else 2 := by
  have H : ∀ b t, (Finset.univ.filter (fun j => short b t j)).card =
      if t = 0 then 1 else 2 := by decide
  rw [smallSlots_eq,H]

def counts (r : ℕ) : ℕ := (Finset.univ.filter (fun t => (smallSlots w t).card = r)).card

theorem counts_eq (r : ℕ) :
    counts w r = n * (if r = 1 then 1 else if r = 2 then 2 else 0) := by
  rw [counts, Finset.card_filter, Fintype.sum_prod_type]
  simp only [smallSlots_card]
  change (∑ _i : ZMod n, ∑ j : Fin 3, if (if j = 0 then 1 else 2) = r then 1 else 0 : ℕ) = _
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  by_cases h : r = 1
  · subst r
    decide
  by_cases g : r = 2
  · subst r
    decide
  simp [h,g,Ne.symm h,Ne.symm g]

/-- Opposite slots in the order 01,02,03,12,13,23. -/
def opposite : Fin 6 → Fin 6 := ![5,4,3,2,1,0]

theorem opposite_disjoint : ∀ i j,
    opposite i = j ↔ (Slot.endpoints i).1 ≠ (Slot.endpoints j).1 ∧
      (Slot.endpoints i).1 ≠ (Slot.endpoints j).2 ∧
      (Slot.endpoints i).2 ≠ (Slot.endpoints j).1 ∧
      (Slot.endpoints i).2 ≠ (Slot.endpoints j).2 := by decide

def weight : ℕ := (Finset.univ.filter (fun i => w i = true)).card
def hasOpp (t : Tet n) : Prop := ∃ i ∈ smallSlots w t, opposite i ∈ smallSlots w t
instance (t : Tet n) : Decidable (hasOpp w t) := by unfold hasOpp; infer_instance

theorem opposite_iff (t : Tet n) : hasOpp w t ↔ w t.1 = true ∧ t.2 ≠ 0 := by
  have H : ∀ b t, (∃ i ∈ Finset.univ.filter (fun j => short b t j),
      opposite i ∈ Finset.univ.filter (fun j => short b t j)) ↔ b = true ∧ t ≠ 0 := by decide
  rw [hasOpp,smallSlots_eq,H]

theorem opposite_count : (Finset.univ.filter (hasOpp w)).card = 2 * weight w := by
  rw [Finset.card_filter, Fintype.sum_prod_type,weight,Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [opposite_iff]
  cases w i <;> decide

end CFMPA.Family
