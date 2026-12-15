import Lean_Code.Proofs.Cover.Transport

/-! Absence of endpoint reversal implies the deck action has no fixed edge.
The face-pairing data alone are not used to assert absence of reversal. -/
noncomputable section
namespace CFMPA.Cover
open CFMP7 CFMP7.Realization CFMP7.Spec Equiv
variable {T : Type} (P : Pairing T)
namespace Ring

theorem two_orders {a b : Perm Idx} (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    a = b ∨ a = b * swap 2 3 := by
  have H (i : Idx) (i0 : i ≠ 0) (i1 : i ≠ 1) : a i = b 2 ∨ a i = b 3 := by
    obtain ⟨j,hj⟩ := b.surjective (a i)
    fin_cases j
    · exact (i0 (a.injective (hj.symm.trans h0.symm))).elim
    · exact (i1 (a.injective (hj.symm.trans h1.symm))).elim
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  have h23 := a.injective.ne (by decide : (2:Idx) ≠ 3)
  rcases H 2 (by decide) (by decide) with h2|h2 <;>
    rcases H 3 (by decide) (by decide) with h3|h3
  · exact (h23 (h2.trans h3.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exact (h23 (h2.trans h3.symm)).elim

theorem onSheet_surj (u : SlotAt (T × ℤˣ)) : ∃ w, onSheet w = u := by
  obtain ⟨⟨t,z⟩,k⟩ := u
  let a : Perm Idx := Equiv.ofBijective _ (Slot.order_bijective (Flags.pick k))
  have hi : Glue.index (a 0) (a 1) = k :=
    (by decide : ∀ i, Glue.index (Slot.order (Flags.pick i) 0) (Slot.order (Flags.pick i) 1) = i) k
  by_cases h : z = (Perm.sign a)⁻¹
  · exact ⟨(t,a),Prod.ext (Prod.ext rfl h.symm) hi⟩
  refine ⟨(t,a * swap 2 3),Prod.ext (Prod.ext rfl ?_) ?_⟩
  change (Perm.sign (a * swap 2 3))⁻¹ = z
  rw [map_mul,Perm.sign_swap (by decide),Int.units_ne_iff_eq_neg.mp h]
  simp
  change Glue.index (a (swap (2:Idx) 3 0)) (a (swap (2:Idx) 3 1)) = k
  rw [swap_apply_of_ne_of_ne (by decide) (by decide),
    swap_apply_of_ne_of_ne (by decide) (by decide)]
  exact hi

theorem incompatible (f : T → Idx → Idx → Bool)
    (anti : ∀ t j k, j ≠ k → f t j k ≠ f t k j) (w v : Frame T)
    (h : onSheet v = swapSheet (onSheet w)) (he : badge P f v = badge P f w) : False := by
  obtain ⟨t,a⟩ := w
  obtain ⟨s,b⟩ := v
  have ht : s = t := congrArg (fun u => u.1.1) h
  subst s
  have hs : (Perm.sign b)⁻¹ = -(Perm.sign a)⁻¹ := congrArg (fun u => u.1.2) h
  have hb : f t (b 0) (b 1) = f t (a 0) (a 1) := congrArg Prod.fst he
  have ho : orbit P (t,b) = orbit P (t,a) := congrArg Prod.snd he
  have ab := a.injective.ne (by decide : (0:Idx) ≠ 1)
  have cd := b.injective.ne (by decide : (0:Idx) ≠ 1)
  rcases same_index cd ab (congrArg Prod.snd h) with ⟨h0,h1⟩|⟨h0,h1⟩
  · rcases two_orders h0 h1 with rfl|e
    · exact Int.units_ne_iff_eq_neg.mpr hs rfl
    · have hmem := mem_orbit P (t,b)
      rw [ho] at hmem
      obtain ⟨n,hn⟩ := hmem
      rw [e] at hn
      exact no_reverse P n (t,a) hn
  · rw [h0,h1] at hb
    exact anti t _ _ ab hb.symm
end Ring
open Ring

theorem noFlip_of_coherent [Fintype T]
    (h : ∃ f : T → Idx → Idx → Bool,
      (∀ t j k, j ≠ k → f t j k ≠ f t k j) ∧
      (∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
        f t j k = f (P.mate t i) (P.label t i j) (P.label t i k))) : NoFlip P := by
  obtain ⟨f,anti,hf⟩ := h
  intro u hu
  obtain ⟨w,rfl⟩ := onSheet_surj u
  have H : badge P f w ∈ edgeTags P f hf (read (Q P) (onSheet w)) := ⟨w,rfl,rfl⟩
  rw [hu] at H
  obtain ⟨v,hv,he⟩ := H
  exact incompatible P f anti w v hv he

end CFMPA.Cover
