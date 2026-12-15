import Lean_Code.Foundations.Combinatorics.Construction

/-! A larger ambient vertex type can be chosen at each layer. The
    old construction is transported along the injection. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset
open scoped Classical
variable {V W : Type} {D E : Ball.Complex V} {t : Tet V} (f : V ↪ W)

theorem mem_range_embed {x : V} :
    f x ∈ Set.range (f ∘ t) ↔ x ∈ Set.range t := by
  simp [Set.mem_range]

theorem contains_embed (t : Tet V) (x y : V) :
    contains (f ∘ t) (f x) (f y) ↔ contains t x y := by
  simp only [contains,mem_range_embed]

theorem range_embed {u : Tet V} (h : Set.range t = Set.range u) :
    Set.range (f ∘ t) = Set.range (f ∘ u) := by
  rw [Set.range_comp,Set.range_comp f u,h]

def enlarge (D : Ball.Complex V) : Ball.Complex W where
  blocks := D.blocks.image (fun t => f ∘ t)
  simple := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact f.injective.comp (D.simple _ hs)
  once := by
    intro t ht u hu e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have H : Set.range a = Set.range b := by
      ext x
      rw [← mem_range_embed f,e,mem_range_embed]
    rw [D.once a ha b hb H]

theorem in_enlarge (ht : t ∈ D.blocks) : f ∘ t ∈ (enlarge f D).blocks :=
  mem_image.mpr ⟨t,ht,rfl⟩

theorem outer_embed {a b c : V} (h : outer D a b c) :
    outer (enlarge f D) (f a) (f b) (f c) := by
  obtain ⟨⟨ab,ac,bc,_⟩,s,⟨hs,hc,hm⟩,uniq⟩ := h
  have hh := (contains_embed f s a b).mpr hc
  have hw := (mem_range_embed f).mpr hm
  refine ⟨⟨f.injective.ne ab,f.injective.ne ac,f.injective.ne bc,_,in_enlarge f hs,hh,hw⟩,
    _,⟨in_enlarge f hs,hh,hw⟩,?_⟩
  rintro t ⟨ht,hc',hm'⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  rw [uniq u ⟨hu,(contains_embed f _ _ _).mp hc',(mem_range_embed f).mp hm'⟩]

namespace Hinge.Chain

variable {k : ℕ}

def embed (c : Chain t k) : Chain (f ∘ t) k where
  path := f ∘ c.path
  inj := f.injective.comp c.inj
  left_end := congrArg f c.left_end
  right_end := congrArg f c.right_end
  away i := ⟨f.injective.ne (c.away i).1,f.injective.ne (c.away i).2⟩
  axis := f.injective.ne c.axis

theorem embed_seg (c : Chain t k) (i : Fin (k+1)) :
    (c.embed f).seg i = f ∘ c.seg i := by
  funext j
  fin_cases j <;> rfl

end Hinge.Chain

theorem enlarge_insert (hb : E.blocks = insert t D.blocks) :
    (enlarge f E).blocks = insert (f ∘ t) (enlarge f D).blocks := by
  simp [enlarge,hb]

theorem Construction.enlarge (h : Construction D) : Construction (enlarge f D) := by
  induction h with
  | @single D t hb =>
    exact .single (t := f ∘ t) (by simp [Combinatorics.enlarge,hb])
  | @cap D E t a b c d prev hf fresh hb hr ih =>
    refine .cap ih (outer_embed f hf) (d := f d) ?_ (enlarge_insert f hb) ?_
    · intro s hs
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      exact fun he => fresh u hu ((mem_range_embed f).mp he)
    · rw [Set.range_comp,hr]
      ext w
      simp only [Set.mem_image,Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨x,hx,rfl⟩
        rcases hx with rfl|rfl|rfl|rfl <;> simp
      · rintro (rfl|rfl|rfl|rfl)
        · exact ⟨a,by simp,rfl⟩
        · exact ⟨b,by simp,rfl⟩
        · exact ⟨c,by simp,rfl⟩
        · exact ⟨d,by simp,rfl⟩
  | @hinge D E t k prev c chain allSeg fresh hb ih =>
    refine .hinge ih (c.embed f) ?_ ?_ ?_ (enlarge_insert f hb)
    · intro i
      obtain ⟨s,hs,hr⟩ := chain i
      exact ⟨_,in_enlarge f hs,by rw [c.embed_seg]; exact range_embed f hr⟩
    · intro s hs hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      obtain ⟨i,hi⟩ := allSeg u hu ((contains_embed f _ _ _).mp hh)
      exact ⟨i,by rw [c.embed_seg]; exact range_embed f hi⟩
    · intro s hs hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      exact fresh u hu ((contains_embed f _ _ _).mp hh)

end CFMP7.Combinatorics

