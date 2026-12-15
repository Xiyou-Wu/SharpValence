import Lean_Code.Proofs.Cover.Return

/-! R2 §3. Every ordered pair of distinct endpoints admits two incident
frames. Their orbits identify a pole without choosing a tetrahedral orientation. -/
noncomputable section
namespace CFMPA.Cover
open CFMP7 CFMP7.Realization CFMP7.Spec Equiv
variable {T : Type} (P : Pairing T)
namespace Ring

theorem ordered_frame (j k : Idx) (jk : j ≠ k) : ∃ a : Perm Idx, a 0 = j ∧ a 1 = k := by
  let a : Perm Idx := Equiv.ofBijective _ (Slot.order_bijective (Flags.pick (Glue.index j k)))
  have hi : Glue.index (a 0) (a 1) = Glue.index j k :=
    (by decide : ∀ i, Glue.index (Slot.order (Flags.pick i) 0) (Slot.order (Flags.pick i) 1) = i) _
  rcases same_index (a.injective.ne (by decide)) jk hi with h|h
  · exact ⟨a,h⟩
  · exact ⟨a * swap 0 1,h.2,h.1⟩

def pole (t : T) (j k : Idx) : Set (Set (Frame T)) :=
  {z | ∃ a : Perm Idx, a 0 = j ∧ a 1 = k ∧ orbit P (t,a) = z}

theorem pole_ne (h : NoFlip P) (t : T) (j k : Idx) (jk : j ≠ k) :
    pole P t j k ≠ pole P t k j := by
  intro e
  obtain ⟨a,a0,a1⟩ := ordered_frame j k jk
  have H : orbit P (t,a) ∈ pole P t j k := ⟨a,a0,a1,rfl⟩
  rw [e] at H
  obtain ⟨b,b0,b1,eq⟩ := H
  have hmem := mem_orbit P (t,b)
  rw [eq] at hmem
  have hd : down (onSheet (t,b)) = down (onSheet (t,a)) := by
    simp only [down,onSheet,a0,a1,b0,b1,Glue.index_symm k j]
  have ha := congrArg (fun w : Frame T => w.2 0) (returned P h hmem hd)
  exact jk (a0.symm.trans (ha.symm.trans b0))

variable [Fintype T]

theorem pole_sub (t : T) (i j k : Idx) (ji : j ≠ i) (ki : k ≠ i) :
    pole P t j k ⊆ pole P (P.mate t i) (P.label t i j) (P.label t i k) := by
  rintro _ ⟨a,rfl,rfl,rfl⟩
  refine ⟨(through P (t,a) i).2, ?_, ?_, through_orbit P (t,a) ji ki⟩
  · change P.label t i (a (swap (2:Idx) 3 0)) = _
    rw [swap_apply_of_ne_of_ne (by decide) (by decide)]
  · change P.label t i (a (swap (2:Idx) 3 1)) = _
    rw [swap_apply_of_ne_of_ne (by decide) (by decide)]

theorem pole_across (t : T) (i j k : Idx) (ji : j ≠ i) (ki : k ≠ i) :
    pole P t j k = pole P (P.mate t i) (P.label t i j) (P.label t i k) := by
  refine Set.Subset.antisymm (pole_sub P t i j k ji ki) ?_
  have h := pole_sub P (P.mate t i) (P.label t i i) (P.label t i j) (P.label t i k)
    ((P.label t i).injective.ne ji) ((P.label t i).injective.ne ki)
  rw [P.reverse,P.invLabel,symm_apply_apply,symm_apply_apply] at h
  exact h

end Ring
open Ring

private theorem compare_tag (α : Type) :
    ∃ c : α → α → Bool, ∀ x y, x ≠ y → c x y ≠ c y x := by
  classical
  letI := linearOrderOfSTO (@WellOrderingRel α)
  refine ⟨fun x y => decide (x < y), fun x y h => ?_⟩
  rcases lt_or_gt_of_ne h with l|l <;> simp [l,not_lt_of_ge l.le]

theorem noFlip_iff_coherent [Fintype T] : NoFlip P ↔
    ∃ f : T → Idx → Idx → Bool,
      (∀ t j k, j ≠ k → f t j k ≠ f t k j) ∧
      (∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
        f t j k = f (P.mate t i) (P.label t i j) (P.label t i k)) := by
  refine ⟨?_,noFlip_of_coherent P⟩
  intro h
  obtain ⟨c,hc⟩ := compare_tag (Set (Set (Frame T)))
  refine ⟨fun t j k => c (pole P t j k) (pole P t k j),?_,?_⟩
  · intro t j k jk
    exact hc _ _ (pole_ne P h t j k jk)
  · intro t i j k ji ki _
    dsimp only
    rw [pole_across P t i j k ji ki,pole_across P t i k j ki ji]

end CFMPA.Cover
