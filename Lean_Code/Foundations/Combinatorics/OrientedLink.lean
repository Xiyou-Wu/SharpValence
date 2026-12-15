import Lean_Code.Foundations.Combinatorics.InnerLink

/-! Oriented boundary incidence and exact link size from the two
    endpoints of each oriented sector. No manifold assumption is used
    to assert a connected link. -/
noncomputable section
namespace CFMP7.Ball
open scoped Classical
open Equiv Finset

variable {V : Type} {D : Complex V} {x y z : V}

abbrev StarBlock (D : Complex V) (x y : V) :=
  ↥(D.blocks.filter fun t => contains t x y)

namespace StarBlock

theorem mem (t : StarBlock D x y) : t.val ∈ D.blocks :=
  (mem_filter.mp t.property).1

theorem inc (t : StarBlock D x y) : contains t.val x y :=
  (mem_filter.mp t.property).2

theorem order (t : StarBlock D x y) (ne : x ≠ y) :
    ∃ σ : Equiv.Perm (Fin 4), Perm.sign σ = 1 ∧ t.val (σ 0) = x ∧ t.val (σ 1) = y := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := t.inc
  obtain ⟨σ,hs,ei,ej⟩ := order_pair (show i ≠ j from fun he =>
    ne (hi.symm.trans ((congrArg t.val he).trans hj)))
  exact ⟨σ,hs,ei.symm ▸ hi,ej.symm ▸ hj⟩

def perm (ne : x ≠ y) (t : StarBlock D x y) := (t.order ne).choose
theorem ends (ne : x ≠ y) (t : StarBlock D x y) :
    Perm.sign (perm ne t) = 1 ∧ t.val (perm ne t 0) = x ∧ t.val (perm ne t 1) = y :=
  (t.order ne).choose_spec

variable [Fintype V]

def endpoint (ne : x ≠ y) (k : Fin 4) (h0 : k ≠ 0) (h1 : k ≠ 1)
    (t : StarBlock D x y) : ↥(link D x y) :=
  ⟨t.val (perm ne t k),mem_link.mpr ⟨ne,
    fun he => h0 ((perm ne t).injective (D.simple _ t.mem
      (((t.ends ne).2.1.trans he).symm))),
    fun he => h1 ((perm ne t).injective (D.simple _ t.mem
      (((t.ends ne).2.2.trans he).symm))),
    t.val,t.mem,t.inc,⟨_,rfl⟩⟩⟩

abbrev plus (ne : x ≠ y) : StarBlock D x y → ↥(link D x y) :=
  endpoint ne 2 (by decide) (by decide)
abbrev minus (ne : x ≠ y) : StarBlock D x y → ↥(link D x y) :=
  endpoint ne 3 (by decide) (by decide)

theorem pos (ne : x ≠ y) (t : StarBlock D x y) : oriented t.val x y (plus ne t).val :=
  ⟨perm ne t,(t.ends ne).1,(t.ends ne).2.1,(t.ends ne).2.2,rfl⟩

theorem neg (ne : x ≠ y) (t : StarBlock D x y) : oriented t.val x (minus ne t).val y := by
  refine ⟨perm ne t * (swap 1 3 * swap 2 3),?_,?_,?_,?_⟩
  · rw [map_mul,map_mul,(t.ends ne).1,Perm.sign_swap (by decide),
      Perm.sign_swap (by decide),neg_mul_neg,one_mul,one_mul]
  · exact (t.ends ne).2.1
  · rfl
  · exact (t.ends ne).2.2

theorem split (ne : x ≠ y) (t : StarBlock D x y) (a : ↥(link D x y))
    (ha : a.val ∈ Set.range t.val) : plus ne t = a ∨ minus ne t = a := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨k,rfl⟩ := (perm ne t).surjective i
  have hf := mem_link.mp a.property
  fin_cases k
  · exact (hf.2.1 ((t.ends ne).2.1.symm.trans hi)).elim
  · exact (hf.2.2.1 ((t.ends ne).2.2.symm.trans hi)).elim
  · exact Or.inl (Subtype.ext hi)
  · exact Or.inr (Subtype.ext hi)

theorem occurs (ne : x ≠ y) (a : ↥(link D x y)) :
    ∃ t : StarBlock D x y, plus ne t = a ∨ minus ne t = a := by
  obtain ⟨t,ht,hc,ha⟩ := (mem_link.mp a.property).2.2.2
  let s : StarBlock D x y := ⟨t,mem_filter.mpr ⟨ht,hc⟩⟩
  exact ⟨s,s.split ne a ha⟩

theorem plus_inj (h : Qualified D) (ne : x ≠ y) :
    Function.Injective (plus (D := D) ne) := by
  intro t s he
  apply Subtype.ext
  by_contra ht
  exact h.2.2.1 _ t.mem _ s.mem ht _ _ _ (t.pos ne) (he.symm ▸ s.pos ne)

theorem minus_inj (h : Qualified D) (ne : x ≠ y) :
    Function.Injective (minus (D := D) ne) := by
  intro t s he
  apply Subtype.ext
  by_contra ht
  exact h.2.2.1 _ t.mem _ s.mem ht _ _ _ (t.neg ne) (he.symm ▸ s.neg ne)

theorem no_both (ne : x ≠ y) (a : ↥(link D x y)) (ho : outer D x y a.val)
    (t s : StarBlock D x y) (hp : plus ne t = a) (hm : minus ne s = a) : False := by
  have he : t = s := Subtype.ext (ho.2.unique
    ⟨t.mem,t.inc,⟨_,congrArg Subtype.val hp⟩⟩
    ⟨s.mem,s.inc,⟨_,congrArg Subtype.val hm⟩⟩)
  subst s
  exact (show (2 : Fin 4) ≠ 3 by decide)
    ((perm ne t).injective (D.simple _ t.mem (congrArg Subtype.val (hp.trans hm.symm))))

theorem outer_missing (h : Qualified D) (ne : x ≠ y) (a : ↥(link D x y))
    (hm : (∀ t : StarBlock D x y, plus ne t ≠ a) ∨ (∀ t : StarBlock D x y, minus ne t ≠ a)) :
    outer D x y a.val := by
  have hf := mem_link.mp a.property
  obtain ⟨u,hu,hc,ha⟩ := hf.2.2.2
  let t : StarBlock D x y := ⟨u,mem_filter.mpr ⟨hu,hc⟩⟩
  refine ⟨hf,u,⟨hu,hc,ha⟩,?_⟩
  rintro v ⟨hv,hd,hb⟩
  let s : StarBlock D x y := ⟨v,mem_filter.mpr ⟨hv,hd⟩⟩
  suffices s = t from congrArg Subtype.val this
  have ht := t.split ne a ha
  have hs := s.split ne a hb
  rcases hm with hm|hm
  · exact minus_inj h ne ((hs.resolve_left (hm s)).trans (ht.resolve_left (hm t)).symm)
  · exact plus_inj h ne ((hs.resolve_right (hm s)).trans (ht.resolve_right (hm t)).symm)

end StarBlock

open StarBlock
variable [Fintype V]

theorem valence_lt_link (h : Qualified D) (hr : rim D x y) :
    valence D x y < (link D x y).card := by
  obtain ⟨z,hz⟩ := hr
  have ne := hz.1.1
  let a : ↥(link D x y) := ⟨z,mem_link.mpr hz.1⟩
  by_contra! hle
  have e : Fintype.card (StarBlock D x y) = Fintype.card ↥(link D x y) := by
    simpa only [StarBlock,Fintype.card_coe] using (valence_le_link h ne).antisymm hle
  obtain ⟨t,hp⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨plus_inj h ne,e⟩).2 a
  obtain ⟨s,hm⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨minus_inj h ne,e⟩).2 a
  exact no_both ne a hz t s hp hm

theorem inner_link_card (h : Qualified D) (hi : inner D x y) :
    (link D x y).card = valence D x y := by
  have hs : Function.Surjective (plus (D := D) hi.1) := by
    intro a
    by_contra! hn
    exact hi.2.2 ⟨a.val,outer_missing h hi.1 a (Or.inl hn)⟩
  have hc := (Fintype.bijective_iff_injective_and_card _).mp ⟨plus_inj h hi.1,hs⟩
  simpa only [StarBlock,Fintype.card_coe] using hc.2.symm

theorem balanced (h : Qualified D) : ∀ x a, rim D x a →
    (∃ b, outer D x a b ∧ ∃ t ∈ D.blocks, oriented t x a b) ∧
    (∃ c, outer D x c a ∧ ∃ t ∈ D.blocks, oriented t x c a) := by
  intro x a hr
  have ne : x ≠ a := hr.choose_spec.1.1
  have lt : Fintype.card (StarBlock D x a) < Fintype.card ↥(link D x a) := by
    simpa only [StarBlock,Fintype.card_coe] using valence_lt_link h hr
  have missing (f : StarBlock D x a → ↥(link D x a)) : ∃ z, ∀ t, f t ≠ z := by
    by_contra! hf
    exact lt.not_ge (Fintype.card_le_of_surjective f hf)
  constructor
  · obtain ⟨b,hb⟩ := missing (minus ne)
    obtain ⟨t,ht⟩ := occurs ne b
    have ep := ht.resolve_right (hb t)
    exact ⟨b.val,outer_missing h ne b (Or.inr hb),t.val,t.mem,ep ▸ t.pos ne⟩
  · obtain ⟨c,hc⟩ := missing (plus ne)
    obtain ⟨t,ht⟩ := occurs ne c
    have em := ht.resolve_left (hc t)
    refine ⟨c.val,?_,t.val,t.mem,em ▸ t.neg ne⟩
    obtain ⟨⟨xa,xc,ac,_⟩,s,⟨hs,⟨sx,sa⟩,sc⟩,uniq⟩ := outer_missing h ne c (Or.inl hc)
    refine ⟨⟨xc,xa,ac.symm,s,hs,⟨sx,sc⟩,sa⟩,s,⟨hs,⟨sx,sc⟩,sa⟩,?_⟩
    rintro u ⟨hu,⟨ux,uc⟩,ua⟩
    exact uniq u ⟨hu,⟨ux,ua⟩,uc⟩

end CFMP7.Ball

