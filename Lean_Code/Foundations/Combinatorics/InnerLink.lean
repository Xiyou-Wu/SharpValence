import Lean_Code.Foundations.Shared.Ball

/-! The link of an inner edge has at least seven distinct vertices. The
    argument only uses the orientation and the incidence count. -/
noncomputable section
namespace CFMP7.Ball
open scoped Classical
open Equiv Finset

variable {V : Type} {D : Complex V} {x y : V}

/-- Complete an ordered pair to an even permutation. -/
theorem order_pair {i j : Fin 4} (h : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), Perm.sign σ = 1 ∧ σ 0 = i ∧ σ 1 = j := by
  let τ : Equiv.Perm (Fin 4) := swap 0 i
  let a := τ.symm j
  have ha : 0 ≠ a := by
    intro he
    have e := congrArg τ he
    simp [a,τ] at e
    exact h e
  let ρ := τ * swap 1 a
  have h0 : ρ 0 = i := by
    rw [show ρ 0 = τ (swap 1 a 0) from rfl, swap_apply_of_ne_of_ne (by decide) ha]
    exact swap_apply_left _ _
  have h1 : ρ 1 = j := by simp [ρ,a]
  rcases Int.units_eq_one_or (Perm.sign ρ) with hp|hp
  · exact ⟨ρ,hp,h0,h1⟩
  · refine ⟨ρ * swap 2 3, ?_, ?_, ?_⟩
    · rw [map_mul,hp,Perm.sign_swap (by decide),neg_mul_neg,one_mul]
    · rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by decide) (by decide),h0]
    · rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by decide) (by decide),h1]

theorem oriented_corner {t : Tet V} (ht : t ∈ D.blocks) (ne : x ≠ y)
    (hc : contains t x y) : ∃ z, oriented t x y z ∧ face D x y z := by
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := hc
  obtain ⟨σ,hs,hi,hj⟩ := order_pair (show i ≠ j from fun he => ne (congrArg t he))
  refine ⟨t (σ 2),⟨σ,hs,congrArg t hi,congrArg t hj,rfl⟩,ne,?_,?_,
    t,ht,⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,⟨σ 2,rfl⟩⟩
  · rw [← hi]
    exact (D.simple t ht).ne (σ.injective.ne (by decide))
  · rw [← hj]
    exact (D.simple t ht).ne (σ.injective.ne (by decide))

variable [Fintype V]

def link (D : Complex V) (x y : V) : Finset V := univ.filter (face D x y)

@[simp] theorem mem_link {z : V} : z ∈ link D x y ↔ face D x y z :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem valence_le_link (q : Qualified D) (ne : x ≠ y) :
    valence D x y ≤ (link D x y).card := by
  let S := D.blocks.filter fun t => contains t x y
  have H (t : ↥S) : ∃ z, oriented t.val x y z ∧ face D x y z :=
    oriented_corner (mem_filter.mp t.property).1 ne (mem_filter.mp t.property).2
  choose z hz using H
  let f : ↥S → ↥(link D x y) := fun t => ⟨z t,mem_link.mpr (hz t).2⟩
  have hf : Function.Injective f := by
    intro t s he
    apply Subtype.ext
    by_contra ht
    have ez : z t = z s := congrArg Subtype.val he
    exact q.2.2.1 _ (mem_filter.mp t.property).1 _ (mem_filter.mp s.property).1
      ht x y _ (hz t).1 (ez.symm ▸ (hz s).1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

omit [Fintype V] in
theorem link_embedding {n : ℕ} (S : Finset V) (h : n ≤ S.card) :
    ∃ a : Fin n → V, Function.Injective a ∧ ∀ i, a i ∈ S := by
  let f := (Fintype.equivFinOfCardEq (α := ↥S) (Fintype.card_coe S)).symm
  exact ⟨fun i => (f (Fin.castLE h i)).val,
    Subtype.val_injective.comp (f.injective.comp (Fin.castLE_injective h)),
    fun i => (f _).property⟩

theorem inner_seven (q : Qualified D) (h : inner D x y) :
    ∃ a : Fin 7 → V, Function.Injective a ∧ ∀ i, face D x y (a i) := by
  obtain ⟨a,ha,hm⟩ := link_embedding _ ((q.2.2.2 _ _ h).trans (valence_le_link q h.1))
  exact ⟨a,ha,fun i => mem_link.mp (hm i)⟩

theorem inner_minus_two (q : Qualified D) (h : inner D x y) (u v : V) :
    ∃ a : Fin (valence D x y - 2) → V, Function.Injective a ∧
      ∀ i, face D x y (a i) ∧ a i ≠ u ∧ a i ≠ v := by
  have hc : ({u,v} : Finset V).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le u ({v} : Finset V)
  obtain ⟨a,ha,hm⟩ := link_embedding _
    ((show valence D x y - 2 ≤ (link D x y).card - ({u,v} : Finset V).card by
      have := valence_le_link q h.1
      omega).trans (le_card_sdiff {u,v} (link D x y)))
  refine ⟨a,ha,fun i => ?_⟩
  simpa only [mem_sdiff,mem_link,mem_insert,mem_singleton,not_or] using hm i

end CFMP7.Ball

