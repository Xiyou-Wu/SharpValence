import Lean_Code.Foundations.Flow.StarPositions

/-! Exact obstruction to choosing two groups of five. Each axis supplies
    d-2 eligible vertices. Even an overlap is harmless to the seed if
    its size is within the combined degree excess over seven. -/
namespace CFMP7.Flow
open Ball Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {v : Tet V}

theorem seed_iff_union (q : Qualified D) (h : inner D (v 0) (v 1))
    (h' : inner D (v 2) (v 3)) :
    (∃ f : Split V, SeedOK D v f) ↔ 10 ≤ (marksAt D v 0 1 ∪ marksAt D v 2 3).card := by
  refine ⟨?_,seed_of_union q h h'⟩
  rintro ⟨f,hf⟩
  rw [← hf.count]
  apply card_le_card
  intro z hz
  have hn : z ∉ univ.image v := by
    intro hi
    obtain ⟨i,_,he⟩ := mem_image.mp hi
    exact hf.free z hz ⟨i,he⟩
  rcases mem_union.mp hz with hx | hy
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_link.mpr (hf.sx i),hn⟩)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_link.mpr (hf.sy i),hn⟩)

theorem exact_card (q : Qualified D) (h : inner D (v 0) (v 1))
    (h' : inner D (v 2) (v 3))
    (h2 : face D (v 0) (v 1) (v 2)) (h3 : face D (v 0) (v 1) (v 3)) :
    (marksAt D v 0 1).card + 2 = valence D (v 0) (v 1) := by
  have he : link D (v 0) (v 1) ∩ univ.image v = {v 2,v 3} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hl,hi⟩ := mem_inter.mp hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      have hf := mem_link.mp hl
      fin_cases i
      · exact (hf.2.1 rfl).elim
      · exact (hf.2.2.1 rfl).elim
      · simp
      · simp
    · intro hz
      rw [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_inter.mpr ⟨mem_link.mpr h2,mem_image_of_mem v (mem_univ _)⟩
      · exact mem_inter.mpr ⟨mem_link.mpr h3,mem_image_of_mem v (mem_univ _)⟩
  have hc := card_sdiff_add_card_inter (link D (v 0) (v 1)) (univ.image v)
  rw [he,card_pair h'.1,inner_link_card q h] at hc
  exact hc

theorem overlap_budget (q : Qualified D) (h : inner D (v 0) (v 1))
    (h' : inner D (v 2) (v 3))
    (ht : ∃ t ∈ D.blocks, ∀ i, v i ∈ Set.range t)
    (hi : Function.Injective v) :
    (∃ f : Split V, SeedOK D v f) ↔
      (marksAt D v 0 1 ∩ marksAt D v 2 3).card + 14 ≤
      valence D (v 0) (v 1) + valence D (v 2) (v 3) := by
  obtain ⟨t,ht,hm⟩ := ht
  have hf (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      face D (v i) (v j) (v k) :=
    ⟨hi.ne hij,hi.ne hik,hi.ne hjk,t,ht,⟨hm i,hm j⟩,hm k⟩
  have h0 := exact_card q h h' (hf _ _ _ (by decide) (by decide) (by decide))
    (hf _ _ _ (by decide) (by decide) (by decide))
  let w : Tet V := ![v 2,v 3,v 0,v 1]
  have h1 := exact_card (v := w) q h' h (hf 2 3 0 (by decide) (by decide) (by decide))
    (hf 2 3 1 (by decide) (by decide) (by decide))
  have he : univ.image w = univ.image v := by
    ext z
    simp [Fin.exists_fin_succ,w]
    tauto
  unfold marksAt at h1
  rw [he] at h1
  change (marksAt D v 2 3).card + 2 = valence D (v 2) (v 3) at h1
  rw [seed_iff_union q h h']
  have := card_union_add_card_inter (marksAt D v 0 1) (marksAt D v 2 3)
  omega

theorem axes_seed_iff (q : Qualified D) {t : Tet V} (ht : t ∈ D.blocks)
    (a : Pair) (h : Inside D t a.1) :
    let v := axes t a
    (∃ f : Split V, SeedOK D v f) ↔
      (marksAt D v 0 1 ∩ marksAt D v 2 3).card + 14 ≤
      valence D (v 0) (v 1) + valence D (v 2) (v 3) := by
  have h' : inner D (axes t a 2) (axes t a 3) := by
    obtain ⟨j,b⟩ := a
    cases b
    · exact h.2
    · exact h.1
  exact overlap_budget q (axes_lower a h) h' ⟨t,ht,axes_mem t a⟩ (axes_inj (D.simple _ ht) a)

theorem high_degree_seed (q : Qualified D) (h : inner D (v 0) (v 1))
    (h' : inner D (v 2) (v 3))
    (ht : ∃ t ∈ D.blocks, ∀ i, v i ∈ Set.range t)
    (hi : Function.Injective v) (hd : 12 ≤ valence D (v 0) (v 1)) :
    ∃ f : Split V, SeedOK D v f := by
  obtain ⟨t,ht,hm⟩ := ht
  have hf (k : Fin 4) (h0 : 0 ≠ k) (h1 : 1 ≠ k) :
      face D (v 0) (v 1) (v k) :=
    ⟨h.1,hi.ne h0,hi.ne h1,t,ht,⟨hm 0,hm 1⟩,hm k⟩
  have hc := exact_card q h h' (hf 2 (by decide) (by decide)) (hf 3 (by decide) (by decide))
  exact seed_of_union q h h' ((show 10 ≤ (marksAt D v 0 1).card by omega).trans
    (card_le_card subset_union_left))

end
end CFMP7.Flow
