import Lean_Code.Foundations.Combinatorics.OrientedLink
import Lean_Code.Foundations.Flow.LinkFront

/-! The two faces at a spoke come from actual blocks on either side
    of the link vertex. No global cyclic order or connectivity is assumed. -/
namespace CFMP7.Flow.Spokes
open Ball Ball.StarBlock Finset
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y : V}
  (q : Qualified D) (h : inner D x y)

def outgoing : StarBlock D x y ≃ ↥(link D x y) :=
  Equiv.ofBijective (plus h.1) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨plus_inj q h.1,by simp only [StarBlock,Fintype.card_coe,inner_link_card q h]; rfl⟩)

def incoming : StarBlock D x y ≃ ↥(link D x y) :=
  Equiv.ofBijective (minus h.1) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨minus_inj q h.1,by simp only [StarBlock,Fintype.card_coe,inner_link_card q h]; rfl⟩)

def previous : Equiv.Perm (StarBlock D x y) := (outgoing q h).trans (incoming q h).symm

theorem previous_end (t : StarBlock D x y) :
    incoming q h (previous q h t) = outgoing q h t :=
  (incoming q h).apply_symm_apply _

theorem ends_ne (t : StarBlock D x y) : outgoing q h t ≠ incoming q h t := by
  intro he
  exact (show (2 : Fin 4) ≠ 3 by decide)
    ((perm h.1 t).injective (D.simple _ t.mem (congrArg Subtype.val he)))

theorem previous_ne (t : StarBlock D x y) : previous q h t ≠ t := by
  intro he
  exact ends_ne q h t ((previous_end q h t).symm.trans (congrArg _ he))

theorem corners (t : StarBlock D x y) (z : V) :
    z ∈ Set.range t.val ↔ z = x ∨ z = y ∨
      z = (outgoing q h t).val ∨ z = (incoming q h t).val := by
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨k,rfl⟩ := (perm h.1 t).surjective j
    fin_cases k
    · exact .inl (t.ends h.1).2.1
    · exact .inr (.inl (t.ends h.1).2.2)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  · rintro (rfl|rfl|rfl|rfl)
    · exact t.inc.1
    · exact t.inc.2
    · exact ⟨perm h.1 t 2,rfl⟩
    · exact ⟨perm h.1 t 3,rfl⟩

theorem two_blocks (t s : StarBlock D x y) :
    (outgoing q h t).val ∈ Set.range s.val ↔ s = t ∨ s = previous q h t := by
  have hf := mem_link.mp (outgoing q h t).property
  rw [corners q h]
  simp only [hf.2.1.symm,hf.2.2.1.symm,false_or,Subtype.val_inj]
  rw [show outgoing q h t = incoming q h s ↔ s = previous q h t from by
    rw [← previous_end q h t, (incoming q h).injective.eq_iff,eq_comm]]
  rw [(outgoing q h).injective.eq_iff,eq_comm]

theorem other_ends (t : StarBlock D x y) :
    outgoing q h (previous q h t) ≠ incoming q h t := by
  intro he
  apply previous_ne q h t
  apply Subtype.ext
  apply D.once _ (previous q h t).mem _ t.mem
  ext z
  rw [corners q h,corners q h t,previous_end,he]
  tauto

def position {a : Fin 7 → V} (ha : ∀ i, face D x y (a i)) (j : Fin 7) :=
  (outgoing q h).symm ⟨a j,mem_link.mpr (ha j)⟩

theorem position_eq {a : Fin 7 → V} (ha : ∀ i, face D x y (a i)) (j : Fin 7) :
    (outgoing q h (position q h ha j)).val = a j :=
  congrArg Subtype.val ((outgoing q h).apply_symm_apply _)

theorem position_inj {a : Fin 7 → V} (hi : Function.Injective a)
    (ha : ∀ i, face D x y (a i)) : Function.Injective (position q h ha) := by
  intro i j he
  apply hi
  rw [← position_eq q h ha i,← position_eq q h ha j,he]

/-- At each marked vertex, the parent block and preceding block are
    the only blocks in the original edge star meeting that mark. -/
theorem position_blocks {a : Fin 7 → V} (ha : ∀ i, face D x y (a i)) (j : Fin 7)
    (s : StarBlock D x y) :
    a j ∈ Set.range s.val ↔ s = position q h ha j ∨ s = previous q h (position q h ha j) := by
  rw [← position_eq q h ha j]
  exact two_blocks q h _ _

variable {a : Fin 7 → V} {A : Finset I} {d : I → Fin 4 → V}

def from_names (hi : Function.Injective a) (ha : ∀ i, face D x y (a i))
    (name : V → Label (StarBlock D x y))
    (starts : ∀ j, name (a j) = CFMP7.Combinatorics.Layer.old _ (position q h ha j))
    (landing : ∀ i ∈ A, ∀ k, name (d i k) = label (position q h ha) (previous q h) i k) :
    Reading (StarBlock D x y) a A d :=
  ⟨_,_,position_inj q h hi ha,(previous q h).injective,name,starts,landing⟩

end
end CFMP7.Flow.Spokes
