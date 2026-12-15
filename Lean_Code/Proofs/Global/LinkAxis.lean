import Lean_Code.Proofs.Global.LinkFace

/-! R2 §3. A hinge about an incident axis attaches a triangle on two edges. -/
noncomputable section
namespace CFMPA.Corner
open CFMP7 CFMP7.Ball CFMP7.Combinatorics.Hinge Finset
open scoped Classical
abbrev Δ4 := CFMP7.Combinatorics.Hinge.Δ
variable {V : Type} [Fintype V] {D E : Ball.Complex V} {t : Tet V} {x : V} {k : ℕ}

def flat (v : Corner.Δ) : Δ4 :=
  ⟨![0,v.val 0,v.val 1,v.val 2],by
    constructor
    · intro i
      fin_cases i <;> simp <;> exact v.property.1 _
    · simpa [Fin.sum_univ_four, Fin.sum_univ_three] using v.property.2⟩

theorem flat_inj : Function.Injective flat := by
  intro v w h
  apply Subtype.ext
  funext i
  have hh := congrFun (congrArg Subtype.val h) i.succ
  fin_cases i <;> exact hh

theorem flat_cont : Continuous flat := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact Corner.Hinge.cont_coord 0
  · exact Corner.Hinge.cont_coord 1
  · exact Corner.Hinge.cont_coord 2

theorem unflat (v : Δ4) (h : v.val 0 = 0) : ∃ w, flat w = v := by
  have ht := v.property.2
  rw [Fin.sum_univ_four,h,zero_add] at ht
  refine ⟨⟨fun i => v.val i.succ,fun i => v.property.1 _,by rw [Fin.sum_univ_three]; exact ht⟩,
    Subtype.ext ?_⟩
  funext i
  fin_cases i
  · exact h.symm
  · rfl
  · rfl
  · rfl

theorem triangle_range (ht : Function.Injective t) :
    triangle t (t 0) = Set.range (cell t ∘ flat) := by
  ext v
  constructor
  · rintro ⟨hv,hs,h0,hm⟩
    obtain ⟨w,rfl⟩ := in_cell ht hv hs hm
    rw [coord ht] at h0
    obtain ⟨u,rfl⟩ := unflat w h0
    exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    simp only [Function.comp_apply]
    refine ⟨cell_nonneg _,?_,coord ht _ 0,fun i hi => by_contra fun hn => hi (zero_off _ _ hn)⟩
    unfold cell
    rw [sum_comm]
    simpa using (flat u).property.2

theorem disk_base (ht : Function.Injective t) (hx : x ∈ Set.range t)
    (h : link D x = triangle t x) : Disk D x := by
  obtain ⟨i,rfl⟩ := hx
  let e := Equiv.swap (0 : Fin 4) i
  have e0 : e 0 = i := Equiv.swap_apply_left _ _
  have he : Set.range (t ∘ e) = Set.range t := e.surjective.range_comp _
  have h' : triangle t (t i) = triangle (t ∘ e) ((t ∘ e) 0) := by
    simp only [triangle,Function.comp_apply,e0,he]
  unfold Disk
  rw [h,h',triangle_range (ht.comp e.injective)]
  let q := Equiv.ofInjective _ ((cell_inj (ht.comp e.injective)).comp flat_inj)
  have hq : Continuous q := ((cell_cont _).comp flat_cont).rangeFactorization
  exact ⟨hq.homeoOfEquivCompactToT2⟩

theorem disk_axis (c : Chain t k)
    (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i))
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
    (ht : Function.Injective t) (hb : link E (t 0) = link D (t 0) ∪ triangle t (t 0)) (prev : Disk D (t 0)) : Disk E (t 0) := by
  let R := link D (t 0) ∩ {v | v (t 1) = 0}
  let f := c.fan chain allSeg
  have hc : IsCompact (link D (t 0)) := isCompact_iff_compactSpace.mpr prev.some.compactSpace
  have hr : IsCompact R := hc.inter_right (isClosed_eq (continuous_apply _) continuous_const)
  have hc0 (w : Corner.Δ) : c.chart (flat w) ∈ link D (t 0) := by
    obtain ⟨p,hp⟩ := Chain.project_onto k (flat w)
    have h0 := (f.axis (flat w)).1
    change c.chart (flat w) (t 0) = 0 at h0
    rw [← hp,c.chart_project] at h0 ⊢
    obtain ⟨s,hs,he⟩ := chain p.1
    rw [link,Set.mem_setOf_eq]
    refine ⟨s,hs,by rw [he]; exact ⟨0,rfl⟩,cell_nonneg _,?_,h0,?_⟩
    · unfold Chain.spread cell
      rw [sum_comm]
      simpa using p.2.property.2
    · intro i hi
      rw [he]
      exact by_contra fun hn => hi (zero_off _ _ hn)
  have eq : link D (t 0) = R ∪ Set.range (c.chart ∘ flat) := by
    ext v
    constructor
    · intro hv
      by_cases h : v (t 1) = 0
      · exact Or.inl ⟨hv,h⟩
      obtain ⟨s,hs,hx,hv,h1,h0,hm⟩ := hv
      obtain ⟨i,hi⟩ := allSeg s hs ⟨hx,hm _ h⟩
      rw [hi] at hm
      obtain ⟨w,rfl⟩ := in_cell (c.simple i) hv h1 hm
      have hh := c.chart_project (i,w)
      change c.chart (Chain.project (i,w)) = cell (c.seg i) w at hh
      have hw := (f.axis (Chain.project (i,w))).1
      change c.chart _ _ = _ at hw
      rw [hh,h0] at hw
      obtain ⟨u,hu⟩ := unflat _ hw.symm
      exact Or.inr ⟨u,by rw [Function.comp_apply,hu,hh]⟩
    · rintro (h|⟨u,rfl⟩)
      · exact h.1
      · exact hc0 u
  have p := f.patch ht fresh
  have q : Corner.Hinge.Patch R (c.chart ∘ flat) (cell t ∘ flat) := by
    refine ⟨c.chart_inj.comp flat_inj,(cell_inj ht).comp flat_inj,
      c.chart_cont.comp flat_cont,(cell_cont _).comp flat_cont,?_,?_,?_⟩
    · intro v w
      exact (p.edge (flat v) (flat w)).trans (and_congr_left' flat_inj.eq_iff)
    · intro v hv
      have h := (f.axis (flat v)).2.symm.trans hv.2
      exact div_eq_zero_iff.mpr (Or.inl h)
    · intro v hv
      obtain ⟨s,hs,_,h,h1,h0,hm⟩ := hv.1
      exact p.new_rest _ ⟨⟨h,h1,s,hs,hm⟩,Or.inl h0⟩
  have hh := q.attach hr
  rw [← eq,← triangle_range ht,← hb] at hh
  exact ⟨prev.some.trans hh.some.symm⟩

end CFMPA.Corner
