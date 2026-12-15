import Lean_Code.Proofs.Cover.Diagonal

/-! Independent stellar subdivisions of the boundary triangles. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}

theorem simultaneous {J : Type} [Fintype J] (before after : J → Surface V)
    (step : ∀ i R, (∀ t ∈ R, ∃ j, j ≠ i ∧ (t ∈ before j ∨ t ∈ after j)) →
      Refines (R ∪ before i) (R ∪ after i)) :
    Refines (⋃ i, before i) (⋃ i, after i) := by
  let W (S : Finset J) (i : J) := if i ∈ S then after i else before i
  suffices ∀ S, Refines (⋃ i, before i) (⋃ i, W S i) by simpa [W] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [W]; exact .refl _
  | @insert i S hi ih =>
    let R : Surface V := {t | ∃ j, j ≠ i ∧ t ∈ W S j}
    have left : (⋃ j, W S j) = R ∪ before i := by
      ext t
      constructor
      · intro ht
        obtain ⟨j,hj⟩ := mem_iUnion.mp ht
        by_cases h : j = i
        · exact Or.inr (by simpa [W,h,hi] using hj)
        exact Or.inl ⟨j,h,hj⟩
      rintro (⟨j,_,hj⟩|h)
      · exact mem_iUnion.mpr ⟨j,hj⟩
      exact mem_iUnion.mpr ⟨i,by simpa [W,hi]⟩
    have right : (⋃ j, W (insert i S) j) = R ∪ after i := by
      ext t
      constructor
      · intro ht
        obtain ⟨j,hj⟩ := mem_iUnion.mp ht
        by_cases h : j = i
        · exact Or.inr (by simpa [W,h] using hj)
        exact Or.inl ⟨j,h,by simpa [W,h] using hj⟩
      rintro (⟨j,h,hj⟩|h)
      · exact mem_iUnion.mpr ⟨j,by simpa [W,h] using hj⟩
      exact mem_iUnion.mpr ⟨i,by simpa [W]⟩
    apply ih.trans
    rw [left,right]
    apply step
    rintro t ⟨j,h,hj⟩
    refine ⟨j,h,?_⟩
    unfold W at hj
    split at hj <;> tauto

variable (s : Collar D F I)

theorem faces (full : s.Full) : outside D = ⋃ i, ({s.r.base i} : Surface V) := by
  ext t
  constructor
  · rintro ⟨a,b,c,h,rfl⟩
    obtain ⟨i,hi,_⟩ := s.port_face_cover full h
    exact mem_iUnion.mpr ⟨i,hi.symm⟩
  intro h
  obtain ⟨i,rfl⟩ := mem_iUnion.mp h
  exact ⟨_,_,_,s.r.face i,rfl⟩

theorem before_after {j : F} {t : Set V}
    (ht : t ∈ ({s.r.base j} : Surface V) ∨ t ∈ fan (s.r.base j) (s.r.d j)) :
    t ⊆ s.r.cap j := by
  intro u hu
  rw [s.r.mem_cap]
  rcases ht with h|⟨x,hx,y,hy,_,rfl⟩
  · exact Or.inl ((show t = s.r.base j from h) ▸ hu)
  rcases (show u = x ∨ u = y ∨ u = s.r.d j from hu) with rfl|rfl|rfl <;> tauto

theorem tips [Fintype F] (full : s.Full) :
    Refines (outside D) (⋃ i, fan (s.r.base i) (s.r.d i)) := by
  rw [faces s full]
  apply simultaneous
  intro i R h
  refine Refines.face R (s.r.base i) (s.r.d i) ?_ ?_ ?_ (fun he => s.r.fresh i (s.r.used he))
  · obtain ⟨ab,ac,bc,_⟩ := (s.r.face i).1
    simp [Roof.base,ab,ac,bc]
  · intro t hm hsub
    obtain ⟨j,hj,ht⟩ := h _ hm
    exact hj (s.r.once i j (fun _ hu => s.r.old_in_cap (s.r.used (i := i) hu)
      (before_after s ht (hsub hu)))).symm
  intro t ht hv
  obtain ⟨j,hj,hh⟩ := h _ ht
  rcases (s.r.mem_cap _ _).mp (before_after s hh hv) with he|he
  · exact s.r.fresh i (s.r.used he)
  exact hj (s.r.injective he).symm

end CFMPA.Cover.Stellar
