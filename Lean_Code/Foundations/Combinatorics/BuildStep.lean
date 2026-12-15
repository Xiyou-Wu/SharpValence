import Lean_Code.Foundations.Combinatorics.Built

/-! Primitive growth operations, including the case where the ambient
    vertex type changes before a new layer. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset
open scoped Classical
variable {V W : Type} {D E : Ball.Complex V} {t : Tet V} (f : V ↪ W)

theorem valence_enlarge (D : Ball.Complex V) (x y : V) :
    valence (enlarge f D) (f x) (f y) = valence D x y := by
  let F : Tet V → Tet W := fun s => f ∘ s
  have hi : Function.Injective F := fun _ _ he => funext fun i =>
    f.injective (congrFun he i)
  unfold valence
  change ((D.blocks.image F).filter _).card = _
  rw [filter_image,card_image_of_injective _ hi]
  congr 1
  ext s
  simp only [mem_filter,F,contains_embed]

theorem inner_enlarge {x y : V} (h : inner D x y) :
    inner (enlarge f D) (f x) (f y) := by
  obtain ⟨ne,⟨t,ht,hc⟩,hr⟩ := h
  refine ⟨f.injective.ne ne,⟨_,in_enlarge f ht,(contains_embed f _ _ _).mpr hc⟩,?_⟩
  rintro ⟨z,⟨_,hx,hy,_⟩,s,⟨hs,hc,hm⟩,uniq⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
  obtain ⟨i,rfl⟩ := hm
  have he := (contains_embed f u x y).mp hc
  apply hr
  refine ⟨u i,⟨ne,fun h => hx (congrArg f h),fun h => hy (congrArg f h),
    u,hu,he,⟨i,rfl⟩⟩,u,⟨hu,he,⟨i,rfl⟩⟩,?_⟩
  rintro v ⟨hv,hh,hv'⟩
  have eq := uniq _ ⟨in_enlarge f hv,(contains_embed f _ _ _).mpr hh,
    (mem_range_embed f).mpr hv'⟩
  exact funext fun j => f.injective (congrFun eq j)

theorem range_insert_embed {a b c d : V} (hr : Set.range t = {a,b,c,d}) :
    Set.range (f ∘ t) = {f a,f b,f c,f d} := by
  rw [Set.range_comp,hr]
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

theorem ShellDegree.enlarge (h : ShellDegree D) : ShellDegree (enlarge f D) := by
  induction h with
  | @single D t hb =>
    exact .single (t := f ∘ t) (by simp [Combinatorics.enlarge,hb])
  | @cap D E t a b c d prev hf fresh hb hr ih =>
    refine .cap ih (outer_embed f hf) (d := f d) ?_ (enlarge_insert f hb)
      (range_insert_embed f hr)
    intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    exact fun he => fresh u hu ((mem_range_embed f).mp he)
  | @hinge D E t a b c d prev hc hd fresh hb hr hs h7 ih =>
    refine .hinge ih (outer_embed f hc) (outer_embed f hd) ?_ (enlarge_insert f hb)
      (range_insert_embed f hr) (inner_enlarge f hs) ?_
    · intro s hs hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      exact fresh u hu ((contains_embed f _ _ _).mp hh)
    · rwa [valence_enlarge]

theorem Built.enlarge (h : Built D) : Built (enlarge f D) :=
  ⟨h.1.enlarge f,h.2.enlarge f⟩

def appendBlock (D : Ball.Complex V) (t : Tet V) (inj : Function.Injective t)
    (fresh : ∀ s ∈ D.blocks, Set.range s ≠ Set.range t) : Ball.Complex V where
  blocks := insert t D.blocks
  simple _ h := (mem_insert.mp h).elim (fun e => e.symm ▸ inj) (D.simple _)
  once := by
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · rfl
    · exact (fresh v hv' e.symm).elim
    · exact (fresh u hu' e).elim
    · exact D.once _ hu' _ hv' e

theorem Built.add_cap {a b c d : V} (old : Built D) (hf : outer D a b c)
    (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
    (inj : Function.Injective t) (hr : Set.range t = {a,b,c,d}) :
    ∃ E : Ball.Complex V, E.blocks = insert t D.blocks ∧ Built E := by
  have hh (s) (hs : s ∈ D.blocks) : Set.range s ≠ Set.range t :=
    fun h => fresh s hs (by rw [h,hr]; simp)
  exact ⟨appendBlock D t inj hh,rfl,old.cap hf fresh rfl hr⟩

theorem Built.add_hinge {k : ℕ} (old : Built D) (c : Hinge.Chain t k)
    (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i))
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3)) (long : 5 ≤ k) :
    ∃ E : Ball.Complex V, E.blocks = insert t D.blocks ∧ Built E ∧
      inner E (t 0) (t 1) ∧ valence E (t 0) (t 1) = k+2 := by
  have hh (s) (hs : s ∈ D.blocks) : Set.range s ≠ Set.range t :=
    fun h => fresh s hs (by rw [contains,h]; exact ⟨⟨2,rfl⟩,⟨3,rfl⟩⟩)

  have inj : Function.Injective t := by
    have h01 := c.axis
    have h23 : t 2 ≠ t 3 := by
      rw [← c.left_end,← c.right_end]
      exact c.inj.ne (by simp only [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_last]; omega)
    have h := c.away 0
    have h' := c.away (Fin.last (k+1))
    rw [c.left_end] at h
    rw [c.right_end] at h'
    intro i j e
    fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> grind
  let E := appendBlock D t inj hh
  have hb : E.blocks = insert t D.blocks := rfl
  exact ⟨E,hb,old.hinge c chain allSeg fresh hb long,c.closes chain allSeg fresh hb,
    c.degree_after chain allSeg fresh hb⟩

end CFMP7.Combinatorics

