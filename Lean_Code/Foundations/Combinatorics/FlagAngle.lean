import Lean_Code.Foundations.Combinatorics.FlagCycle

/-! The dihedral angle read at an original occurrence is unaffected by
    reversing either endpoint pair. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Flags Assembly
open scoped Classical

variable {V : Type} (p : V → V3)

theorem swap_first (x y a b : V) :
    angleAt p ![y,x,a,b] = angleAt p ![x,y,a,b] := by
  change Gram.angle (X p y x) (X p y a) (X p y b) (X p x a) (X p x b) (X p a b) = _
  rw [X_eq p y x,Gram.angle_swap_root]
  rfl

theorem swap_last (x y a b : V) :
    angleAt p ![x,y,b,a] = angleAt p ![x,y,a,b] := by
  change Gram.angle (X p x y) (X p x b) (X p x a) (X p y b) (X p y a) (X p b a) = _
  rw [X_eq p b a,Gram.angle_swap_opp]
  rfl

theorem index_angle (v : Tet V) (α β : Fin 4 → Fin 4)
    (ha : Function.Injective α) (hb : Function.Bijective β)
    (he : Glue.index (α 0) (α 1) = Glue.index (β 0) (β 1)) :
    angleAt p (v ∘ α) = angleAt p (v ∘ β) := by
  have H : ∀ i j k l : Fin 4, i ≠ j → k ≠ l → Glue.index i j = Glue.index k l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by decide
  have h := H _ _ _ _ (ha.ne (by decide)) (hb.1.ne (by decide)) he
  have h' (i : Fin 4) (h0 : i ≠ 0) (h1 : i ≠ 1) : α i = β 2 ∨ α i = β 3 := by
    obtain ⟨j,hj⟩ := hb.2 (α i)
    have h2 := ha.ne h0
    have h3 := ha.ne h1
    fin_cases j
    · rcases h with ⟨e,f⟩|⟨e,f⟩
      · exact (h2 (hj.symm.trans e.symm)).elim
      · exact (h3 (hj.symm.trans f.symm)).elim
    · rcases h with ⟨e,f⟩|⟨e,f⟩
      · exact (h3 (hj.symm.trans f.symm)).elim
      · exact (h2 (hj.symm.trans e.symm)).elim
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  have hl : (α 2 = β 2 ∧ α 3 = β 3) ∨ (α 2 = β 3 ∧ α 3 = β 2) := by
    have ne := ha.ne (show (2 : Fin 4) ≠ 3 by decide)
    rcases h' 2 (by decide) (by decide) with a|a <;>
      rcases h' 3 (by decide) (by decide) with b|b
    · exact (ne (a.trans b.symm)).elim
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨a,b⟩
    · exact (ne (a.trans b.symm)).elim

  change angleAt p ![v (α 0),v (α 1),v (α 2),v (α 3)] =
    angleAt p ![v (β 0),v (β 1),v (β 2),v (β 3)]
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases hl with ⟨c,d⟩|⟨c,d⟩ <;> rw [a,b,c,d]
  · exact swap_last _ _ _ _ _
  · exact swap_first _ _ _ _ _
  · rw [swap_first p (v (β 0)) (v (β 1)),swap_last]

theorem rotated_six (v : Tet V) (q : Local) (i : Fin 6) :
    sixAt p v (Slot.perm q i) = sixAt p (v ∘ Slot.order q) i := by
  unfold sixAt
  rcases Slot.by_vertices q i with h|h
  · rw [h]; rfl
  · rw [h]; exact X_eq _ _ _

variable {T U : Type} {P : Realization.Pairing T} {Q : Pairing T} {R : Pairing U}
  {m : Marking R Q} {r : Relabel P (Glue.pairing Q)}
  (W : Window m r)

theorem Window.flag_angle (p : W.l.Rep) (z : Flag U) :
    let k := (r.symm.slot (position (m.flag z))).2
    angleAt p.val (W.v z.1.1 ∘ (r.σ (m.label z.1.1) ∘ Slot.order (pick k))) =
      angleAt p.val ![W.a z,W.b z,W.c z,W.d z] := by
  intro k
  let σ := r.σ (m.label z.1.1)
  have he : Glue.index (σ (Slot.endpoints k).1) (σ (Slot.endpoints k).2) = slot (localOf z) :=
    congrArg Prod.snd (r.slotsEquiv.apply_symm_apply (position (m.flag z)))
  change _ = angleAt p.val (W.v z.1.1 ∘ Slot.order (localOf z))
  apply index_angle p.val _ _ _ (σ.injective.comp (Slot.order_bijective _).1)
    (Slot.order_bijective _)
  have h : ∀ i, Slot.order (pick i) 0 = (Slot.endpoints i).1 ∧
      Slot.order (pick i) 1 = (Slot.endpoints i).2 := by decide
  rw [Function.comp_apply,Function.comp_apply,(h k).1,(h k).2,he]
  exact (Glue.index_vertex _).symm

theorem Window.flag_read (p : W.l.Rep) (z : Flag U) (l : Edge R → ℝ)
    (hl : ∀ i, Limits.X l (m.slot r z.1.1 i) =
      W.value p (mark (z.1.1,(r.slot (m.label z.1.1,i)).2))) :
    Limits.θ l (m.slot r z.1.1 ∘ rotate (r.symm.slot (position (m.flag z))).2) =
      angleAt p.val ![W.a z,W.b z,W.c z,W.d z] := by
  rw [← W.flag_angle p z]
  unfold Limits.θ rotate
  simp only [Function.comp_apply,hl,W.value_slot,rotated_six]
  rfl

end CFMP7.Combinatorics

