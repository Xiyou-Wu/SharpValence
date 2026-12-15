import Lean_Code.Foundations.Annulus.Chart
import Lean_Code.Foundations.Assembly.Sources

/-! R1 §4 to the finite-ball theorem. The chart and its total area
bound are independent of every branch and of the sign of A. -/
namespace CFMP7.Annulus
open Ball Real
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v t : Tet V}
  {p : V → V3} {R : Frames} {a : Pair} {n : V → Spec.V4}

theorem Chart.gap_zero (C : Chart D v n) (hi : Function.Injective v)
    (j : Fin 4) (h : rim D (waist v j).1 (waist v j).2) : C.gap j = 0 := by
  have hr := C.radial _ _ h
  have hl := C.controls hi
  have h2 := C.contained ((C.members (v 2)).mpr ⟨hi.ne (by decide),hi.ne (by decide)⟩)
  have h3 := C.contained ((C.members (v 3)).mpr ⟨hi.ne (by decide),hi.ne (by decide)⟩)
  have hn : 0 ≤ C.gap j := by
    fin_cases j <;> simp [Chart.gap, waist, hl.lower, hl.upper, hl.leftWidth, hl.rightWidth] <;>
      linarith [le_abs_self (C.middle (v 2)), le_abs_self (C.middle (v 3)),
        le_abs_self (C.H-C.middle (v 2)), le_abs_self (C.H-C.middle (v 3))]
  exact le_antisymm (by unfold Chart.gap; linarith) hn

omit [DecidableEq V] in
theorem inactive_rim (ht : t ∈ D.blocks) (a : Pair) (j : Fin 4)
    (h : active D (axes t a) j = false) :
    rim D (waist (axes t a) j).1 (waist (axes t a) j).2 := by
  have hi := Ball.axes_inj (D.simple _ ht) a
  have hh (i k : Fin 4) (hik : i ≠ k) (hn : ¬inner D (axes t a i) (axes t a k)) :
      rim D (axes t a i) (axes t a k) := by
    by_contra hb
    exact hn ⟨hi.ne hik,⟨t,ht,axes_mem t a i,axes_mem t a k⟩,hb⟩
  simp only [active,decide_eq_false_iff_not] at h
  fin_cases j <;> simp [waist] at h ⊢ <;> exact hh _ _ (by decide) h

theorem Chart.contactData (C : Chart D (axes t a) (transformed p R a)) (ht : t ∈ D.blocks)
    (hx : cosh C.H = X p (axes t a 0) (axes t a 1)) : ContactData D t p R a := by
  have hi := Ball.axes_inj (D.simple _ ht) a
  unfold ContactData
  dsimp only
  rw [← rayWidth_eq]
  exact ⟨C.H,C.gap,C.middle,C.pos,hx,C.controls hi,C.sum_gap hi,
    fun j hj => C.gap_zero hi j (inactive_rim ht a j hj),fun _ hf => C.packed_valid hf hi⟩

theorem projection_of_charts (ht : t ∈ D.blocks)
    (h : ∀ a : Pair, Inside D t a.1 →
      ∃ C : Chart D (axes t a) (transformed p R a), cosh C.H = X p (axes t a 0) (axes t a 1)) :
    Ball.Projection D t p R := by
  apply projection_of_contacts ht
  intro a ha
  obtain ⟨C,hx⟩ := h a ha
  exact C.contactData ht hx

theorem positive_of_charts (ht : t ∈ D.blocks)
    (hw : A p t ≤ 0 → Nonempty (Winding.BallMovie D t p R))
    (hr : ∀ a : Pair, Inside D t a.1 → Run D (axes t a))
    (h : ∀ a : Pair, Inside D t a.1 →
      ∃ C : Chart D (axes t a) (transformed p R a), cosh C.H = X p (axes t a 0) (axes t a 1)) :
    0 < A p t :=
  Winding.positive_of_movie ht hw (routing_of_run hr) (projection_of_charts ht h)

end
end CFMP7.Annulus
