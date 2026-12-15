import Lean_Code.Foundations.Geometry.SeamFiber

/-! A sequence of face crossings has a finite description consisting
of its endpoint labels, the coordinate permutation and the coordinates
that have to vanish. Redundant zero coordinates are harmless. -/
namespace CFMP7.Realization
open Set Spec
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}
  (c : Compatible P G)

def Permits (t s : T) (Z : Set Idx) (σ : Equiv.Perm Idx) : Prop :=
  ∀ x : Piece (G t), (∀ i ∈ Z, x.val i = 0) →
    ∃ y : Piece (G s), y.val = move σ x.val ∧ point c t x = point c s y

theorem specializes (t s : T) (x : Piece (G t)) (y : Piece (G s))
    (e : point c t x = point c s y) :
    ∃ σ, y.val = move σ x.val ∧ Permits c t s {i | x.val i = 0} σ := by
  refine seam_property c (fun u => ∃ σ, u.2.val = move σ x.val ∧
    Permits c t u.1 {i | x.val i = 0} σ) ?_ e ⟨Equiv.refl _,rfl,fun a _ => ⟨a,rfl,rfl⟩⟩
  intro u v h
  cases h with
  | face b i w =>
    rintro ⟨σ,he,hσ⟩
    change w.val = move σ x.val at he
    refine ⟨σ.trans (P.label b i),?_,?_⟩
    · change move _ w.val = _
      rw [he]
      rfl
    intro a ha
    obtain ⟨z,hz,eq⟩ := hσ a ha
    have zero : z.val i = 0 := by
      rw [hz]
      exact ha (σ.symm i) (show move σ x.val i = 0 by rw [← he]; exact w.property.2)

    let f : Face (G b) i := ⟨z.val,z.property,zero⟩
    refine ⟨⟨((c b i).faceEquiv f).val,((c b i).faceEquiv f).property.1⟩,?_,
      eq.trans (glued_pair c b i f)⟩
    change move _ z.val = _
    rw [hz]
    rfl


theorem compact_seams [Finite T] :
    IsCompact {z : Pieces G × Pieces G | Quot.mk (Seam c) z.1 = Quot.mk (Seam c) z.2} := by
  let L (t s : T) (Z : Set Idx) (σ : Equiv.Perm Idx) :=
    {p : Piece (G t) × Piece (G s) | (∀ i ∈ Z, p.1.val i = 0) ∧ p.2.val = move σ p.1.val}
  let f (t s : T) : Piece (G t) × Piece (G s) → Pieces G × Pieces G :=
    fun p => (⟨t,p.1⟩,⟨s,p.2⟩)
  have he : {z : Pieces G × Pieces G | Quot.mk (Seam c) z.1 = Quot.mk (Seam c) z.2} =
      ⋃ t, ⋃ s, ⋃ Z, ⋃ σ, ⋃ _ : Permits c t s Z σ, f t s '' L t s Z σ := by
    ext z
    constructor
    · rcases z with ⟨⟨t,x⟩,⟨s,y⟩⟩
      intro h
      obtain ⟨σ,hy,hh⟩ := specializes c t s x y h
      simp only [mem_iUnion]
      exact ⟨t,s,_,σ,hh,⟨x,y⟩,⟨fun _ h => h,hy⟩,rfl⟩
    · simp only [mem_iUnion]
      rintro ⟨t,s,Z,σ,h,⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      obtain ⟨w,hw,eq⟩ := h x hx
      have hh : w = y := Subtype.ext (hw.trans hy.symm)
      subst w
      exact eq
  rw [he]
  refine isCompact_iUnion fun t => isCompact_iUnion fun s => isCompact_iUnion fun Z =>
    isCompact_iUnion fun σ => isCompact_iUnion fun _ => IsCompact.image ?_ ?_
  · apply IsClosed.isCompact
    unfold L
    simp only [setOf_and, setOf_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)) continuous_const).inter
        (isClosed_eq (by fun_prop) (continuous_pi fun k => (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)))
  · have H (j : T) : Continuous (@Sigma.mk T (fun t => Piece (G t)) j) := continuous_sigmaMk
    exact ((H t).comp continuous_fst).prodMk ((H s).comp continuous_snd)

theorem closed_projection [Finite T] : IsClosedMap (Quot.mk (Seam c)) := by
  intro S hs
  rw [← isQuotientMap_quot_mk.isClosed_preimage]
  have e : Quot.mk (Seam c) ⁻¹' (Quot.mk (Seam c) '' S) =
      Prod.snd '' ({z : Pieces G × Pieces G | Quot.mk (Seam c) z.1 = Quot.mk (Seam c) z.2}
        ∩ Prod.fst ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y,hy,eq⟩
      exact ⟨(y,x),⟨eq,hy⟩,rfl⟩
    · rintro ⟨⟨y,x⟩,⟨eq,hy⟩,rfl⟩
      exact ⟨y,hy,eq⟩
  rw [e]
  exact (((compact_seams c).inter_right (hs.preimage continuous_fst)).image continuous_snd).isClosed


theorem glued_t2 [Finite T] : T2Space (Glued c) := by
  let q := Quot.mk (Seam c)
  have hc (z : Glued c) : IsClosed (q ⁻¹' {z}) := by
    obtain ⟨x,rfl⟩ := Quot.exists_rep z
    exact (compact_seams c).isClosed.preimage (continuous_id.prodMk (continuous_const (y := x)))
  letI : CompactSpace (Pieces G) := by
    constructor
    simpa using (isCompact_sigma (t := fun i => (Set.univ : Set (Piece (G i))))
      (Set.finite_univ : (Set.univ : Set T).Finite) (fun _ _ => isCompact_univ))
  rw [t2Space_iff]
  intro x y ne
  have hd : Disjoint (q ⁻¹' {x}) (q ⁻¹' {y}) :=
    (Set.disjoint_singleton.mpr ne).preimage q
  obtain ⟨U,V,ho,hv,hu,hw,dis⟩ := normal_separation (hc x) (hc y) hd
  refine ⟨(q '' Uᶜ)ᶜ,(q '' Vᶜ)ᶜ,(closed_projection c _ ho.isClosed_compl).isOpen_compl,
    (closed_projection c _ hv.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro ⟨a,ha,eq⟩
    exact ha (hu eq)
  · rintro ⟨a,ha,eq⟩
    exact ha (hw eq)
  · apply Set.disjoint_left.mpr
    intro z h k
    obtain ⟨a,rfl⟩ := Quot.exists_rep z
    exact Set.disjoint_left.mp dis (show a ∈ U from Classical.byContradiction fun hh => h ⟨a,hh,rfl⟩)
      (Classical.byContradiction fun hh => k ⟨a,hh,rfl⟩)

end CFMP7.Realization
