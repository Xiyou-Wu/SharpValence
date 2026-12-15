import Lean_Code.Interfaces.Branch

/-! A fixed point of the sheet involution is necessarily the centre
of an edge. On the rest of the axis the two barycentric masses distinguish
the ordered ends. The frame cannot return with exchanged incident faces. -/
noncomputable section
namespace CFMPA.Review.Branch
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Topology Equiv Set
open CFMPA.Cover CFMPA.Cover.Ring CFMPA.Review.Germs
open scoped Classical
variable {T : Type} (P : Pairing T)

def centers : Set (FixedCore P) := Set.range (centerOf P)

theorem centers_finite [Fintype T] : (centers P).Finite := Set.finite_range _

theorem regular_away (t : T) (x : Piece standard) (h : regular (G := fun _ : T => standard) ⟨t,x⟩) :
    Spec.point (standard_compatible P) t x ∉ centers P := by
  rintro ⟨e,he⟩
  obtain ⟨⟨b,s⟩,rfl⟩ := Spec.onto P e
  have H := seam_property (standard_compatible P) regular
    (fun _ _ h' => regular_across _ h') he.symm h
  have E : ∀ s : Fin 6, ∃ i j : Idx, i ≠ j ∧
      (Slot.endpoints s).1 ≠ i ∧ (Slot.endpoints s).2 ≠ i ∧
      (Slot.endpoints s).1 ≠ j ∧ (Slot.endpoints s).2 ≠ j := by decide
  obtain ⟨i,j,ne,ai,bi,aj,bj⟩ := E s
  have hv : (asPiece (middle s)).val = (middle s).val :=
    asPiece_val (mid_block ((by decide : ∀ s : Fin 6,
      (Slot.endpoints s).1 ≠ (Slot.endpoints s).2) s))
  exact ne (H i j (by change (asPiece (middle s)).val i = 0; rw [hv]; exact mid_zero ai bi)
    (by change (asPiece (middle s)).val j = 0; rw [hv]; exact mid_zero aj bj))

private theorem fixed_singular (t : T) (z : ℤˣ) (x : Piece standard)
    (h : Spec.point (standard_compatible (Q P)) (t,z) x =
      Spec.point (standard_compatible (Q P)) (t,-z) x) :
    ¬ regular (G := fun _ : T => standard) ⟨t,x⟩ := by
  intro hr
  rcases (regular_fiber (standard_compatible (Q P))
    (x := ⟨(t,z),x⟩) hr).mp h with e|e
  · have eq : z = -z := congrArg (fun u : Reps (T × ℤˣ) => u.1.2) e
    exact Int.units_ne_iff_eq_neg.mpr eq rfl
  · have H : ∃ i, P.mate t i = t ∧ x.val i = 0 ∧ x.val (P.label t i i) = 0 := by
      generalize hy : (⟨(t,-z),x⟩ : Reps (T × ℤˣ)) = y at e
      cases e with
      | face u i w =>
        exact ⟨i,(congrArg (fun p : Reps (T × ℤˣ) => p.1.1) hy).symm,w.property.2,
          congrArg (fun p : Reps (T × ℤˣ) => p.2.val (P.label t i i)) hy |>.trans
            (((standard_compatible (Q P)) _ _).faceEquiv w).property.2⟩
    obtain ⟨i,hi,zi,zj⟩ := H
    exact (P.free t i).elim (fun n => n hi) (fun n => n (hr _ _ zj zi))

private theorem choose_frame (t : T) (z : ℤˣ) (x : Piece standard)
    (hs : ¬ regular (G := fun _ : T => standard) ⟨t,x⟩) :
    ∃ a : Perm Idx, (onSheet (t,a)).1 = (t,z) ∧ x.val (a 2) = 0 ∧ x.val (a 3) = 0 := by
  unfold regular at hs
  push Not at hs
  obtain ⟨i,j,hi,hj,ne⟩ := hs
  obtain ⟨b,bi,bj⟩ := ordered_frame i j ne
  let a := b * swap (0:Idx) 2 * swap 1 3
  have h2 : x.val (a 2) = 0 := by change x.val (b 0) = 0; rw [bi]; exact hi
  have h3 : x.val (a 3) = 0 := by change x.val (b 1) = 0; rw [bj]; exact hj
  by_cases e : (onSheet (t,a)).1.2 = z
  · exact ⟨a,Prod.ext rfl e,h2,h3⟩
  refine ⟨(flip (t,a)).2,?_,h3,h2⟩
  change (onSheet (flip (t,a))).1 = _
  rw [onSheet_flip]
  exact Prod.ext rfl (neg_eq_iff_eq_neg.mpr (Int.units_ne_iff_eq_neg.mp e))

variable [Fintype T]

private theorem trace_frame (w : Frame T) (x : Piece standard) (h0 : x.val (w.2 0) ≠ 0)
    (h1 : x.val (w.2 1) ≠ 0) (u : T × ℤˣ)
    (eq : Spec.point (standard_compatible (Q P)) (onSheet w).1 x =
      Spec.point (standard_compatible (Q P)) u x) :
    ∃ v ∈ orbit P w, (onSheet v).1 = u ∧
      x.val (v.2 0) = x.val (w.2 0) ∧ x.val (v.2 1) = x.val (w.2 1) := by
  refine seam_property (standard_compatible (Q P))
    (fun p => ∃ v ∈ orbit P w, (onSheet v).1 = p.1 ∧
      p.2.val (v.2 0) = x.val (w.2 0) ∧ p.2.val (v.2 1) = x.val (w.2 1))
    ?_ eq ⟨w,mem_orbit P w,rfl,rfl,rfl⟩
  rintro _ _ ⟨b,i,y⟩ ⟨v,hv,hb,hy0,hy1⟩
  change (onSheet v).1 = b at hb
  subst b
  change y.val (v.2 0) = _ at hy0
  change y.val (v.2 1) = _ at hy1
  have n0 : v.2 0 ≠ i := fun e => h0 (hy0.symm.trans (e ▸ y.property.2))
  have n1 : v.2 1 ≠ i := fun e => h1 (hy1.symm.trans (e ▸ y.property.2))
  refine ⟨through P v i,?_,by rw [through_sheet]; rfl,?_,?_⟩
  · have m := mem_orbit P (through P v i)
    rw [through_orbit P v n0 n1] at m
    obtain ⟨n,hn⟩ := hv
    obtain ⟨k,hk⟩ := m
    exact ⟨k+n,by rw [Function.iterate_add_apply,hn,hk]⟩
  · change move (P.label v.1 i) y.val (P.label v.1 i (v.2 0)) = _
    rw [move_at,hy0]
  · change move (P.label v.1 i) y.val (P.label v.1 i (v.2 1)) = _
    rw [move_at,hy1]

theorem fixed_center (y : FixedCore (Q P)) (fixed : turn P y = y) : erase P y ∈ centers P := by
  obtain ⟨⟨⟨t,z⟩,x⟩,rfl⟩ := Quot.exists_rep y
  obtain ⟨a,hs,h2,h3⟩ := choose_frame t z x (fixed_singular P t z x fixed.symm)
  have ht := x.property.total
  unfold mass at ht
  rw [← Equiv.sum_comp a x.val,Fin.sum_univ_four,h2,h3] at ht
  have hb := ((standard_block _).mp x.property).2.2
  have h0 : x.val (a 0) ≠ 0 := by linarith [hb (a 1)]
  have h1 : x.val (a 1) ≠ 0 := by linarith [hb (a 0)]
  have eq : x.val (a 0) = x.val (a 1) := by
    by_contra ne
    obtain ⟨⟨s,b⟩,m,hb',b0,b1⟩ := trace_frame P (t,a) x h0 h1 (t,-z) (by rw [hs]; exact fixed.symm)
    have st : s = t := congrArg Prod.fst hb'
    subst s
    have H (i : Idx) (hi : x.val i ≠ 0) : i = a 0 ∨ i = a 1 := by
      obtain ⟨k,rfl⟩ := a.surjective i
      fin_cases k
      · exact .inl rfl
      · exact .inr rfl
      · exact (hi h2).elim
      · exact (hi h3).elim
    change x.val (b 0) = x.val (a 0) at b0
    change x.val (b 1) = x.val (a 1) at b1
    have e0 := (H (b 0) (b0.symm ▸ h0)).resolve_right
      (fun he => ne (b0.symm.trans (congrArg x.val he)))
    have e1 := (H (b 1) (b1.symm ▸ h1)).resolve_left
      (fun he => ne ((congrArg x.val he).symm.trans b1))
    rcases two_orders e0 e1 with e|e
    · subst b
      exact Int.units_ne_iff_eq_neg.mpr (congrArg Prod.snd (hs.symm.trans hb')) rfl
    · obtain ⟨n,hn⟩ := m
      rw [e] at hn
      exact no_reverse P n (t,a) hn
  refine ⟨Spec.read P (t,Glue.index (a 0) (a 1)),?_⟩
  have ne := a.injective.ne (by decide : (0:Idx) ≠ 1)
  change proj P t (middle _) = Spec.point (standard_compatible P) t x
  rw [middle_index ne]
  apply congrArg (Spec.point (standard_compatible P) t)
  apply Subtype.ext
  rw [asPiece_val (mid_block ne)]
  funext i
  obtain ⟨k,rfl⟩ := a.surjective i
  fin_cases k <;> simp [mid,midVec,h2,h3] <;> linarith

theorem cover : IsCoveringMapOn (erase P) (centers P)ᶜ := by
  exact cover_free P (fun y h e => h (fixed_center P y e))

end CFMPA.Review.Branch
#print axioms CFMPA.Review.Branch.cover
