import Lean_Code.Proofs.Family.Construction

/-! Combinatorial isomorphisms permit arbitrary permutation of tetrahedra
and arbitrary vertex permutations at each tetrahedron. Adapted from
CFMP7.Combinatorics.Relabel, allowing the tetrahedra to move. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 Spec
variable {n : ℕ} {w v : Word n}

@[ext] structure Iso (w v : Word n) where
  f : Tet n ≃ Tet n
  σ : Tet n → Equiv.Perm (Fin 4)
  mate : ∀ t i, f ((pairing w).mate t i) = (pairing v).mate (f t) (σ t i)
  label : ∀ t i j, σ ((pairing w).mate t i) ((pairing w).label t i j) =
    (pairing v).label (f t) (σ t i) (σ t j)

def permSlot (g : Equiv.Perm (Fin 4)) (j : Fin 6) :=
  Glue.index (g (Slot.endpoints j).1) (g (Slot.endpoints j).2)

theorem permSlot_index (g : Equiv.Perm (Fin 4)) (j k : Fin 4) (ne : j ≠ k) :
    permSlot g (Glue.index j k) = Glue.index (g j) (g k) := by
  have H : ∀ i j : Fin 4, i ≠ j →
      Slot.endpoints (Glue.index i j) = (i,j) ∨ Slot.endpoints (Glue.index i j) = (j,i) :=
    by decide
  unfold permSlot
  rcases H j k ne with e|e
  · rw [e]
  · rw [e, Glue.index_symm (g j)]

theorem permSlot_inv (g : Equiv.Perm (Fin 4)) (j : Fin 6) :
    permSlot g.symm (permSlot g j) = j := by
  have H : ∀ i, (Slot.endpoints i).1 ≠ (Slot.endpoints i).2 ∧
      Glue.index (Slot.endpoints i).1 (Slot.endpoints i).2 = i := by decide
  change permSlot g.symm (Glue.index (g _) (g _)) = _
  rw [permSlot_index _ _ _ (g.injective.ne (H j).1)]
  simp [(H j).2]

def slotPerm (g : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  ⟨permSlot g,permSlot g.symm,permSlot_inv g,permSlot_inv g.symm⟩

namespace Iso
variable (F : Iso w v)
def symm : Iso v w where
  f := F.f.symm
  σ t := (F.σ (F.f.symm t)).symm
  mate t i := by
    obtain ⟨s,rfl⟩ := F.f.surjective t
    obtain ⟨j,rfl⟩ := (F.σ s).surjective i
    rw [← F.mate,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  label t i j := by
    obtain ⟨s,rfl⟩ := F.f.surjective t
    obtain ⟨a,rfl⟩ := (F.σ s).surjective i
    obtain ⟨b,rfl⟩ := (F.σ s).surjective j
    simp only [← F.mate,← F.label,Equiv.symm_apply_apply]

def slot (s : SlotAt (Tet n)) : SlotAt (Tet n) :=
  (F.f s.1,permSlot (F.σ s.1) s.2)
theorem slot_inv (s : SlotAt (Tet n)) : F.symm.slot (F.slot s) = s := by
  simp [slot,symm,permSlot_inv]

def slotEquiv : Equiv.Perm (SlotAt (Tet n)) :=
  ⟨F.slot,F.symm.slot,F.slot_inv,by
    intro s
    simp [slot,symm]
    exact Prod.ext rfl (permSlot_inv (F.σ (F.f.symm s.1)).symm s.2)⟩

def project : Edge (pairing w) → Edge (pairing v) := Quot.lift
  (fun s => read (pairing v) (F.slot s)) (by
    rintro _ _ ⟨t,i,j,k,ji,ki,jk⟩
    simp only [slot,permSlot_index _ j k jk,
      permSlot_index _ _ _ (((pairing w).label t i).injective.ne jk), F.mate, F.label]
    exact Quot.sound (.face (F.f t) (F.σ t i) (F.σ t j) (F.σ t k)
      ((F.σ t).injective.ne ji) ((F.σ t).injective.ne ki) ((F.σ t).injective.ne jk)))

theorem project_read (s : SlotAt (Tet n)) :
    F.project (read (pairing w) s) = read (pairing v) (F.slot s) := rfl

theorem project_inj : Function.Injective F.project := by
  have H : Function.LeftInverse F.symm.project F.project := by
    intro e
    obtain ⟨s,rfl⟩ := onto _ e
    rw [project_read, project_read,slot_inv]
  exact H.injective

variable [NeZero n]

theorem valence_map (t : Tet n) (j : Fin 6) :
    valence v (F.f t) (permSlot (F.σ t) j) = valence w t j := by
  have he : slots (pairing v) (F.project (read (pairing w) (t,j))) =
      (slots (pairing w) (read (pairing w) (t,j))).map F.slotEquiv.toEmbedding := by
    ext s
    obtain ⟨s,rfl⟩ := F.slotEquiv.surjective s
    rw [← Equiv.toEmbedding_apply F.slotEquiv, Finset.mem_map']
    simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and]
    change F.project (read (pairing w) s) = F.project _ ↔ _
    exact F.project_inj.eq_iff
  exact (congrArg Finset.card he).trans (Finset.card_map _)

theorem smallSlots_map (t : Tet n) :
    smallSlots v (F.f t) = (smallSlots w t).map (slotPerm (F.σ t)).toEmbedding := by
  ext j
  obtain ⟨k,rfl⟩ := (slotPerm (F.σ t)).surjective j
  rw [← Equiv.toEmbedding_apply (slotPerm (F.σ t)),Finset.mem_map']
  simp only [smallSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Eq.congr (F.valence_map t k) rfl

theorem isX (t : Tet n) : (F.f t).2 = 0 ↔ t.2 = 0 := by
  have h := congrArg Finset.card (F.smallSlots_map t)
  rw [Finset.card_map,smallSlots_card,smallSlots_card] at h
  split_ifs at h <;> simp_all

theorem short_map (t : Tet n) (j k : Fin 4) (ne : j ≠ k) :
    short (v (F.f t).1) (F.f t).2 (Glue.index (F.σ t j) (F.σ t k)) =
    short (w t.1) t.2 (Glue.index j k) := by
  have H := F.valence_map t (Glue.index j k)
  rw [permSlot_index _ _ _ ne,valence_formula,valence_formula] at H
  have h := NeZero.ne n
  split_ifs at H <;> simp_all

end Iso
end CFMPA.Family
