import Lean_Code.Proofs.Descent.LinkChart

/-! Extend corner potentials to the entire triangles with constant jumps.
No continuity of a pickCorner potential is required. Ties inside paired sides
are broken on the same preferred copy of the side. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMPA.Descent.Germ
open scoped Classical

variable {T : Type} (P : Pairing T)

def prefer (t : T) (l : Idx) : Prop :=
  WellOrderingRel (t,l) (P.mate t l,P.label t l l)

theorem prefer_iff (t : T) (l : Idx) :
    prefer P (P.mate t l) (P.label t l l) ↔ ¬prefer P t l := by
  letI := linearOrderOfSTO (@WellOrderingRel (T × Idx))
  have ne : (P.mate t l,P.label t l l) ≠ (t,l) := by
    intro e
    exact (P.free t l).elim (fun h => h (congrArg Prod.fst e))
      (fun h => h (congrArg Prod.snd e))
  unfold prefer
  rw [P.reverse,P.invLabel,Equiv.symm_apply_apply]
  change (P.mate t l,P.label t l l) < (t,l) ↔ ¬ (t,l) < (P.mate t l,P.label t l l)
  exact ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (le_of_not_gt h) ne⟩

def rank (t : T) (l j : Idx) := if prefer P t l then j else P.label t l j

theorem rank_inj (t : T) (l : Idx) : Function.Injective (rank P t l) := by
  by_cases h : prefer P t l
  · simp [rank,h,Function.Injective]
  · intro j k e
    exact (P.label t l).injective (by simpa only [rank,if_neg h] using e)

theorem rank_across (t : T) (l j : Idx) :
    rank P (P.mate t l) (P.label t l l) (P.label t l j) = rank P t l j := by
  by_cases h : prefer P t l <;> simp [rank,prefer_iff,h,P.invLabel]

variable {i : Idx}

def Candidate (x : Cut i) (j : Idx) := j ≠ i ∧ x.val j ≠ 0

def First (t : T) (x : Cut i) (j : Idx) := Candidate x j ∧
  ∀ l, x.val l = 0 → ∀ k, Candidate x k → rank P t l j ≤ rank P t l k

theorem candidate (x : Cut i) : ∃ j, Candidate x j := by
  obtain ⟨j,hj,h⟩ := x.property.1.another i
  exact ⟨j,hj.symm,h.ne'⟩

theorem first_exists (t : T) (x : Cut i) : ∃ j, First P t x j := by
  obtain ⟨j,hj⟩ := candidate x
  by_cases hz : ∃ l, x.val l = 0
  swap
  · exact ⟨j,hj,fun l hl => (hz ⟨l,hl⟩).elim⟩
  obtain ⟨l,hl⟩ := hz
  let s := Finset.univ.filter (Candidate x)
  obtain ⟨a,ha,min⟩ := Finset.exists_min_image s (rank P t l)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hc := (Finset.mem_filter.mp ha).2
  refine ⟨a,hc,?_⟩
  intro m hm b hb
  by_cases e : m = l
  · rw [e]; exact min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  have hlo : l ≠ i := by rintro rfl; linarith [x.property.2]
  have hmo : m ≠ i := by rintro rfl; linarith [x.property.2]
  have only : ∀ i l m a b : Fin 4, l ≠ i → m ≠ i → m ≠ l →
      a ≠ i → a ≠ l → a ≠ m → b ≠ i → b ≠ l → b ≠ m → a = b := by intros; omega
  have eq := only i l m a b hlo hmo e hc.1
    (fun f => hc.2 (f.symm ▸ hl)) (fun f => hc.2 (f.symm ▸ hm)) hb.1
    (fun f => hb.2 (f.symm ▸ hl)) (fun f => hb.2 (f.symm ▸ hm))
  rw [eq]

def pickCorner (t : T) (x : Cut i) : Idx := (first_exists P t x).choose

theorem choice_spec (t : T) (x : Cut i) : First P t x (pickCorner P t x) :=
  (first_exists P t x).choose_spec

theorem moved_candidate (x : Cut i) (σ : Equiv.Perm Idx) (j : Idx) :
    Candidate (movedCut σ x) (σ j) ↔ Candidate x j := by
  simp [Candidate,movedCut,move]

theorem chosen_across (t : T) (x : Cut i) (l : Idx) (hl : x.val l = 0) :
    pickCorner P (P.mate t l) (movedCut (P.label t l) x) = P.label t l (pickCorner P t x) := by
  let σ := P.label t l
  let y := movedCut σ x
  obtain ⟨j,hj⟩ := σ.surjective (pickCorner P (P.mate t l) y)
  have h := choice_spec P (P.mate t l) y
  rw [← hj] at h
  have H := choice_spec P t x
  have he := h.2 (σ l) (by simp [y,movedCut,move,hl]) _
    ((moved_candidate x σ _).mpr H.1)
  simp only [σ,rank_across] at he
  have ge := H.2 l hl j ((moved_candidate x σ _).mp h.1)
  exact hj.symm.trans (congrArg σ (rank_inj P t l (le_antisymm he ge)))

def extend (c : Occ T → F) : Lift T := fun a x =>
  c (mark a.1 a.2 (pickCorner P a.1 x) (choice_spec P a.1 x).1.1)

theorem colors_extend (c : Occ T → F) : colors (extend P c) = c := by
  funext s
  obtain ⟨⟨t,i⟩,j,ne⟩ := s
  have h := (choice_spec P t (polePoint ne)).1
  exact congrArg c (mark_ext rfl rfl (pole_other ne h.1 h.2))

theorem extend_matches {c : Occ T → F} (hc : Valid P c) : Matches P (extend P c) := by
  intro t i l x y hx hy
  have li : l ≠ i := by rintro rfl; linarith [x.property.2]
  have H := (choice_spec P t x).1
  have K := (choice_spec P t y).1
  have e (u : Cut i) (hu : u.val l = 0) :
      extend P c (P.mate t l,P.label t l i) (movedCut (P.label t l) u) =
      c (across P t i l (pickCorner P t u) (choice_spec P t u).1.1) :=
    congrArg c (mark_ext rfl rfl (chosen_across P t u l hu))
  rw [e x hx,e y hy]
  exact hc t i l li _ _ H.1 K.1 (fun f => H.2 (f.symm ▸ hx)) (fun f => K.2 (f.symm ▸ hy))

end CFMPA.Descent.Link
