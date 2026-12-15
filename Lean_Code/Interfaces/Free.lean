import Lean_Code.Interfaces.BranchAxis

/-! No return of the ordered ends guarantees a genuine double cover
on the entire fixed core, including its boundary and all edge points. -/
noncomputable section
namespace CFMPA.Review.Branch
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Topology Equiv Set
open CFMPA.Cover CFMPA.Review.Germs
open scoped Classical
variable {T : Type} (P : Pairing T)

theorem mid_pos {j k : Idx} (jk : j ≠ k) : (mid j k).val j = 1/2 ∧ (mid j k).val k = 1/2 := by
  simp [mid,midVec,jk,jk.symm]

theorem mid_unique {j k a b : Idx} (jk : j ≠ k) (ab : a ≠ b)
    (e : (mid j k).val = (mid a b).val) : Glue.index j k = Glue.index a b := by
  have H (l : Idx) (hl : (mid j k).val l = 1/2) : l = a ∨ l = b := by
    by_contra! h
    rw [e,mid_zero h.1.symm h.2.symm] at hl
    norm_num at hl
  rcases H j (mid_pos jk).1 with rfl|rfl <;> rcases H k (mid_pos jk).2 with rfl|rfl
  · exact (jk rfl).elim
  · rfl
  · exact Glue.index_symm _ _
  · exact (jk rfl).elim

theorem centers_inj : Function.Injective (centerOf P) := by
  intro e f hef
  obtain ⟨⟨t,s⟩,rfl⟩ := Spec.onto P e
  obtain ⟨⟨u,r⟩,rfl⟩ := Spec.onto P f
  have ne := (by decide : ∀ i : Fin 6, (Slot.endpoints i).1 ≠ (Slot.endpoints i).2)
  have ix := (by decide : ∀ i : Fin 6,
    Glue.index (Slot.endpoints i).1 (Slot.endpoints i).2 = i)
  let A (p : Reps T) := ∃ j k : Idx, j ≠ k ∧ p.2.val = (mid j k).val ∧
    Spec.read P (p.1,Glue.index j k) = Spec.read P (t,s)
  have h : A ⟨u,asPiece (middle r)⟩ := by
    refine seam_property (standard_compatible P) A ?_
      (show TopOrient.proj P t (middle s) = TopOrient.proj P u (middle r) from hef)
      ⟨_,_,ne s,asPiece_val (mid_block (ne s)),by dsimp only; rw [ix]⟩
    rintro _ _ ⟨v,i,x⟩ ⟨j,k,jk,hx,he⟩
    change x.val = (mid j k).val at hx
    have hz : (mid j k).val i = 0 := hx ▸ x.property.2
    have ji : j ≠ i := by rintro rfl; linarith [(mid_pos jk).1]
    have ki : k ≠ i := by rintro rfl; linarith [(mid_pos jk).2]
    refine ⟨P.label v i j,P.label v i k,(P.label v i).injective.ne jk,?_,
      (Quot.sound (Spec.Across.face (P := P) v i j k ji ki jk)).symm.trans he⟩
    change move (P.label v i) x.val = _
    rw [hx,mid_move]
  obtain ⟨j,k,jk,eq,h⟩ := h
  have he := mid_unique jk (ne r) (eq.symm.trans (asPiece_val (mid_block (ne r))))
  dsimp only at h
  rw [he,ix] at h
  exact h.symm

theorem turn_proj (t : T) (z : ℤˣ) (p : Model) :
    turn P (TopOrient.proj (Q P) (t,z) p) = TopOrient.proj (Q P) (t,-z) p := rfl

theorem erase_boundary (y : FixedCore (Q P)) :
    erase P y ∈ Spec.boundary (standard_compatible P) ↔
      y ∈ Spec.boundary (standard_compatible (Q P)) := by
  obtain ⟨⟨⟨t,z⟩,u⟩,rfl⟩ := Quot.exists_rep y
  exact (point_boundary (standard_compatible P) t u).trans
    (point_boundary (standard_compatible (Q P)) (t,z) u).symm

variable [Fintype T]

theorem turn_free (hr : NoReturn P) (y : FixedCore (Q P)) : turn P y ≠ y := by
  intro fixed
  obtain ⟨e,he⟩ := fixed_center P y fixed
  obtain ⟨⟨t,s⟩,rfl⟩ := Spec.onto P e
  let a := ((t,(1:ℤˣ)),s)
  let x := centerOf (Q P) (Spec.read (Q P) a)
  have h : erase P x = erase P y := he
  have fx : turn P x = x := by
    rcases (fiber_iff P _ _).mp h with rfl|rfl
    · exact fixed
    · rw [turn_turn] at fixed
      exact fixed.symm
  have no := noFlip_of_coherent P ((noReturn_iff_coherent P).mp hr)
  exact no a (centers_inj (Q P) fx.symm)

theorem isCovering (hr : NoReturn P) : IsCoveringMap (erase P) :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr (cover_free P (fun y _ => turn_free P hr y))

end CFMPA.Review.Branch
#print axioms CFMPA.Review.Branch.isCovering
