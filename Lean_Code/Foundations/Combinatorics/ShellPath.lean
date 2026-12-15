import Lean_Code.Foundations.Combinatorics.Ridge

/-! Every boundary edge of a shellable complex has a single, complete
    link path. A hinge not sealing that edge can extend the path at one
    end, even when its fresh endpoint is used elsewhere. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Hinge Finset Winding.Relative
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {a b c d x y z w : V} {k : ℕ}

namespace AxisPath

def ExistsPath (D : Ball.Complex V) (x y : V) :=
  ∃ z w k, Nonempty (AxisPath D x y z w k)

theorem one (ht : t ∈ D.blocks) (ne : x ≠ y) (hc : contains t x y)
    (hu : ∀ s ∈ D.blocks, contains s x y → s = t) : ExistsPath D x y := by
  obtain ⟨z,⟨σ,_,rfl,rfl,rfl⟩,_⟩ := oriented_corner ht ne hc
  have inj := (D.simple _ ht).comp σ.injective
  let c : Chain ![t (σ 0), t (σ 1), t (σ 2), t (σ 3)] 0 :=
    { path := ![t (σ 2),t (σ 3)]
      inj := by
        intro i j h
        have hn : t (σ 2) ≠ t (σ 3) := inj.ne (by decide)
        fin_cases i <;> fin_cases j <;> simp [hn,hn.symm] at *
      left_end := rfl
      right_end := rfl
      away i := by
        fin_cases i
        · exact ⟨inj.ne (by decide : (2:Fin 4) ≠ 0),inj.ne (by decide : (2:Fin 4) ≠ 1)⟩
        · exact ⟨inj.ne (by decide : (3:Fin 4) ≠ 0),inj.ne (by decide : (3:Fin 4) ≠ 1)⟩
      axis := ne }
  have he : Set.range t = Set.range (c.seg 0) := by
    ext v
    rw [c.mem_seg]
    change v ∈ Set.range t ↔ v = t (σ 0) ∨ v = t (σ 1) ∨ v = t (σ 2) ∨ v = t (σ 3)
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      fin_cases j <;> simp
    · rintro (rfl|rfl|rfl|rfl) <;> exact ⟨_,rfl⟩
  refine ⟨_,_,0,⟨⟨c,?_,?_⟩⟩⟩
  · intro i
    fin_cases i
    exact ⟨t,ht,he⟩
  · intro s hs hc'
    exact ⟨0,by rw [hu _ hs hc'];exact he⟩

def around (D : Ball.Complex V) (a b : V) : Ball.Complex V where
  blocks := D.blocks.filter fun s => contains s a b
  simple t ht := D.simple t (mem_filter.mp ht).1
  once t ht s hs := D.once t (mem_filter.mp ht).1 s (mem_filter.mp hs).1

def restrict (p : AxisPath D x y z w k) : AxisPath (around D x y) x y z w k where
  c := p.c
  chain i := by
    obtain ⟨s,hs,hh⟩ := p.chain i
    exact ⟨s,mem_filter.mpr ⟨hs,by rw [contains,hh];exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩⟩,hh⟩
  allSeg s hs hc := p.allSeg s (mem_filter.mp hs).1 hc

def lift (p : AxisPath (around D x y) x y z w k) : AxisPath D x y z w k where
  c := p.c
  chain i := by
    obtain ⟨s,hs,hh⟩ := p.chain i
    exact ⟨s,(mem_filter.mp hs).1,hh⟩
  allSeg s hs hc := p.allSeg s (mem_filter.mpr ⟨hs,hc⟩) hc

theorem attach (p : ExistsPath D x y) (hb : E.blocks = insert t D.blocks)
    (ho : outer D x y z) (he : Set.range t = {x,y,z,w})
    (fresh : ∀ s ∈ D.blocks, contains s x y → w ∉ Set.range s) : ExistsPath E x y := by
  obtain ⟨u,v,k,⟨q⟩⟩ := p
  have hf : ∀ s ∈ (around D x y).blocks, w ∉ Set.range s := fun s h =>
    fresh _ (mem_filter.mp h).1 (mem_filter.mp h).2
  have hh : (around E x y).blocks = insert t (around D x y).blocks := by
    have hc : contains t x y := by rw [contains,he];simp
    simp [around,hb,filter_insert,hc]
  have hr : Set.range t = Set.range ![x,y,z,w] := he.trans (block_range _ _ _ _).symm
  rcases q.ends ho with rfl|rfl
  · exact ⟨_,_,_,⟨(q.reverse.restrict.extend hf hh hr).lift⟩⟩
  · exact ⟨_,_,_,⟨(q.restrict.extend hf hh hr).lift⟩⟩

set_option maxHeartbeats 600000 in
theorem attach_face (ih : rim D x y → ExistsPath D x y) (hb : E.blocks = insert t D.blocks)
    (ho : outer D a b c) (he : Set.range t = {a,b,c,d}) (ne : x ≠ y)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c)
    (fresh : ∀ s ∈ D.blocks, contains s x y → d ∉ Set.range s) : ExistsPath E x y := by
  obtain ⟨z,hz,hz'⟩ : ∃ z, outer D x y z ∧ ({a,b,c} : Set V) = {x,y,z} := by
    obtain ⟨h1,h2,h3,_⟩ := ho.1
    suffices ∃ z, x ≠ z ∧ y ≠ z ∧ ({a,b,c} : Set V) = {x,y,z} by
      obtain ⟨z,hx,hy,hz⟩ := this
      exact ⟨z,Roof.outer_reorder ho hz ne hx hy,hz⟩
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> try contradiction
    · exact ⟨c,h2,h3,rfl⟩
    · exact ⟨b,h1,h3.symm,by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
    · exact ⟨c,h3,h2,by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
    · exact ⟨a,h1.symm,h2.symm,by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
    · exact ⟨b,h3.symm,h1,by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
    · exact ⟨a,h2.symm,h1.symm,by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
  apply attach (ih ⟨z,hz⟩) hb hz _ fresh
  rw [he]
  ext u
  have H := Set.ext_iff.mp hz' u
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at H ⊢
  grind

set_option maxHeartbeats 600000 in
theorem step (s : Step D E t a b c d) (ih : ∀ x y, rim D x y → ExistsPath D x y)
    (opt : (∀ s ∈ D.blocks, d ∉ Set.range s) ∨ (outer D a b d ∧
      (∀ s ∈ D.blocks, ¬ contains s c d) ∧ Ball.inner E a b))
    (hr : rim E x y) : ExistsPath E x y := by
  obtain ⟨z,hz⟩ := hr
  have ne := hz.1.1
  by_cases hc : contains t x y
  case neg =>
    have ho : outer D x y z := by
      obtain ⟨hf,u,⟨hu,hh,hm⟩,uniq⟩ := hz
      rw [s.blocks,mem_insert] at hu
      exact ⟨s.face_old hc hf,u,⟨hu.resolve_left (fun h => hc (h ▸ hh)),hh,hm⟩,
        fun v hv => uniq v ⟨s.sub hv.1,hv.2⟩⟩
    obtain ⟨v,w,k,⟨q⟩⟩ := ih _ _ ⟨z,ho⟩
    have e : around D x y = around E x y := by
      have hh : (around D x y).blocks = (around E x y).blocks := by
        simp [around,s.blocks,filter_insert,hc]
      cases ha : around D x y
      cases hb : around E x y
      rw [ha,hb] at hh
      congr
    have p : AxisPath (around E x y) x y v w k := e ▸ q.restrict
    exact ⟨_,_,_,⟨p.lift⟩⟩
  by_cases old : ∃ u ∈ D.blocks, contains u x y
  case neg =>
    refine one (t := t) (by rw [s.blocks];exact mem_insert_self _ _) ne hc ?_
    intro u hu hh
    rw [s.blocks,mem_insert] at hu
    exact hu.resolve_right (fun h => old ⟨u,h,hh⟩)
  obtain ⟨u,hu,⟨ux,uy⟩⟩ := old
  rw [contains,s.loc] at hc
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
  rcases opt with h|⟨hd,hf,hseal⟩
  · have := h u hu
    exact attach_face (ih x y) s.blocks s.old s.loc ne (by grind) (by grind)
      (fun r hr _ => h r hr)
  have hn : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hseal.2.2 ⟨z,hz⟩
    · exact hseal.2.2 (outer_edge hz hseal.1 (by tauto) (by tauto))
  have hcd := hf _ hu
  unfold contains at hcd
  by_cases h : d ∈ Set.range u
  · have he : Set.range t = {a,b,d,c} := by
      rw [s.loc]
      ext
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto
    refine attach_face (ih x y) s.blocks hd he ne (by grind) (by grind) ?_
    rintro r hr ⟨hx,hy⟩ hv
    exact hf r hr ⟨hv,by grind⟩
  · refine attach_face (ih x y) s.blocks s.old s.loc ne (by grind) (by grind) ?_
    rintro r hr ⟨hx,hy⟩ hv
    exact hf r hr ⟨by grind,hv⟩

end AxisPath

theorem Shellable.path (h : Shellable D) : ∀ x y, rim D x y → AxisPath.ExistsPath D x y := by
  induction h with
  | @single D t hb =>
    rintro x y ⟨z,hz⟩
    obtain ⟨ne,_,_,s,hs,hc,_⟩ := hz.1
    exact AxisPath.one hs ne hc (fun u hu _ => by simp [hb] at hu hs;rw [hu,hs])
  | cap _ ho hf hb he ih =>
    exact fun _ _ => AxisPath.step (Step.cap ho hf hb he) ih (Or.inl hf)
  | hinge _ ho hd hf hb he hseal ih =>
    exact fun _ _ => AxisPath.step (Step.hinge ho hd hf hb he hseal) ih (Or.inr ⟨hd,hf,hseal⟩)

end CFMP7.Combinatorics
