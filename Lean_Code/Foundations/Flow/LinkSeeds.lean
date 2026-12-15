import Lean_Code.Foundations.Combinatorics.InnerLink
import Lean_Code.Foundations.Flow.SingleRoutes
import Lean_Code.Foundations.Flow.Handoff

/-! Initial seeds from actual internal links. The Hall form requires
    only ten distinct available marks across the two axes. -/
namespace CFMP7.Flow
open Ball Annulus Finset
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {D : Ball.Complex V} {x y : V}
  {v : Tet V} {n : V → Spec.V4} {p : V → V3}

theorem frozen_routes (q : Qualified D) (h : inner D x y)
    (hz : ∀ i, face D x y i → rim D x i ∧ rim D i y) :
    SingleRoutes D x y := by
  obtain ⟨a,ha,hf⟩ := inner_seven q h
  exact single_of_frozen ha fun i => hz _ (hf i)

theorem frozen_single (q : Qualified D) (h : inner D (v 0) (v 1))
    (hz : ∀ i, face D (v 0) (v 1) i → rim D (v 0) i ∧ rim D i (v 1))
    (C : Chart D v n) (hx : Real.cosh C.H = X p (v 0) (v 1)) :
    Ball.Single D p (v 0) (v 1) :=
  (frozen_routes q h hz).project h.1 C hx

omit [Fintype V] in
theorem choose_both (A B : Finset V) (ha : 5 ≤ A.card) (hb : 5 ≤ B.card)
    (hab : 10 ≤ (A ∪ B).card) :
    ∃ S : Finset V, S ⊆ A ∧ S.card = 5 ∧ 5 ≤ (B \ S).card := by
  by_cases h : 5 ≤ (A \ B).card
  · obtain ⟨S,hs,hc⟩ := exists_subset_card_eq h
    have he : B \ S = B := by
      ext i
      rw [mem_sdiff]
      exact ⟨And.left,fun hi => ⟨hi,fun hh => (mem_sdiff.mp (hs hh)).2 hi⟩⟩
    exact ⟨S,Subset.trans hs sdiff_subset,hc,he.symm ▸ hb⟩
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq
    (show 5 - (A \ B).card ≤ (A ∩ B).card from by
      have := card_sdiff_add_card_inter A B
      omega)
  let S := A \ B ∪ R
  have hd : Disjoint (A \ B) R :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp (hr hj)).2
  have hs : S ⊆ A := union_subset sdiff_subset (Subset.trans hr inter_subset_left)
  have he : S.card = 5 := by unfold S; rw [card_union_of_disjoint hd,hc]; omega
  have hu : A ∪ B = S ∪ B := by
    refine Subset.antisymm ?_ (union_subset (Subset.trans hs subset_union_left) subset_union_right)
    intro i hi
    by_cases h' : i ∈ B
    · exact mem_union_right _ h'
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_right h',h'⟩))
  refine ⟨S,hs,he,?_⟩
  rw [hu] at hab
  have hh := card_union_add_card_inter S B
  rw [inter_comm] at hh
  have := card_sdiff_add_card_inter B S
  omega

def marksAt (D : Ball.Complex V) (v : Tet V) (i j : Fin 4) :=
  link D (v i) (v j) \ univ.image v

theorem enough_marks (q : Qualified D) (h : inner D (v 0) (v 1)) :
    5 ≤ (marksAt D v 0 1).card := by
  obtain ⟨a,ha,hf⟩ := inner_minus_two q h (v 2) (v 3)
  have hs : univ.image a ⊆ marksAt D v 0 1 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,h2,h3⟩ := hf i
    refine mem_sdiff.mpr ⟨mem_link.mpr hi,?_⟩
    intro hm
    obtain ⟨j,_,he⟩ := mem_image.mp hm
    fin_cases j
    · exact hi.2.1 he
    · exact hi.2.2.1 he
    · exact h2 he.symm
    · exact h3 he.symm
  have hd := card_le_card hs
  rw [card_image_of_injective _ ha,card_univ,Fintype.card_fin] at hd
  have := q.2.2.2 _ _ h
  omega

theorem enough_other (q : Qualified D) (h : inner D (v 2) (v 3)) :
    5 ≤ (marksAt D v 2 3).card := by
  obtain ⟨a,ha,hf⟩ := inner_minus_two q h (v 0) (v 1)
  have hs : univ.image a ⊆ marksAt D v 2 3 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,h0,h1⟩ := hf i
    refine mem_sdiff.mpr ⟨mem_link.mpr hi,?_⟩
    intro hm
    obtain ⟨j,_,he⟩ := mem_image.mp hm
    fin_cases j
    · exact h0 he.symm
    · exact h1 he.symm
    · exact hi.2.1 he
    · exact hi.2.2.1 he
  have hd := card_le_card hs
  rw [card_image_of_injective _ ha,card_univ,Fintype.card_fin] at hd
  have := q.2.2.2 _ _ h
  omega

theorem seed_of_union (q : Qualified D) (h : inner D (v 0) (v 1))
    (h' : inner D (v 2) (v 3))
    (hs : 10 ≤ (marksAt D v 0 1 ∪ marksAt D v 2 3).card) :
    ∃ f : Split V, SeedOK D v f := by
  obtain ⟨S,hS,hc,hr⟩ := choose_both _ _ (enough_marks q h) (enough_other q h') hs
  obtain ⟨a,ha,hm⟩ := link_embedding S hc.ge
  obtain ⟨b,hb,hn⟩ := link_embedding _ hr
  have hd : Disjoint (univ.image a) (univ.image b) := by
    refine disjoint_left.mpr ?_
    intro z h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    obtain ⟨j,_,he⟩ := mem_image.mp h2
    exact (mem_sdiff.mp (hn j)).2 (he.symm ▸ hm i)
  refine ⟨emptyBatch a b,?_,?_,fun i => mem_link.mp (mem_sdiff.mp (hS (hm i))).1,
    fun j => mem_link.mp (mem_sdiff.mp (mem_sdiff.mp (hn j)).1).1⟩
  · simp [Ball.old, emptyBatch, card_union_of_disjoint hd,card_image_of_injective _ ha,
      card_image_of_injective _ hb]
  · intro z hz hz'
    obtain ⟨j,rfl⟩ := hz'
    rcases mem_union.mp hz with hl|hr'
    · obtain ⟨i,_,he⟩ := mem_image.mp hl
      exact (mem_sdiff.mp (hS (hm i))).2 (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)
    · obtain ⟨i,_,he⟩ := mem_image.mp hr'
      exact (mem_sdiff.mp (mem_sdiff.mp (hn i)).1).2 (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)

end
end CFMP7.Flow
