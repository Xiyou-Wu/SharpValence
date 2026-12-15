import Lean_Code.Foundations.Winding.RelativeFill
import Lean_Code.Foundations.Winding.Support
import Lean_Code.Foundations.Combinatorics.Shellable

/-! Relative filling of two-cycles by shelling. The step with two old
faces uses the boundary equation only at the newly sealed edge. -/
noncomputable section
namespace CFMP7.Winding.Relative
open Ball Finset Combinatorics
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {x y z a b c d : V}

def Triple (t : Tet V) (x y z : V) := contains t x y ∧ z ∈ Set.range t

theorem orient_triple (h : oriented t x y z) : Triple t x y z := by
  obtain ⟨σ,_,rfl,rfl,rfl⟩ := h
  exact ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,⟨_,rfl⟩⟩

theorem no_reverse (ht : Function.Injective t) (h : oriented t x y z) :
    ¬oriented t y x z := by
  obtain ⟨σ,hs,hx,hy,hz⟩ := h
  have hh : oriented t y x (t (σ 3)) := by
    refine ⟨σ * (Equiv.swap 0 1 * Equiv.swap 2 3),?_,hy,hx,rfl⟩
    rw [map_mul,map_mul,hs,Equiv.Perm.sign_swap (by decide),Equiv.Perm.sign_swap (by decide),
      neg_mul_neg,one_mul,one_mul]
  intro hn
  exact (by decide : (3:Fin 4) ≠ 2) (σ.injective (ht ((oriented_unique ht hh hn).trans hz.symm)))

theorem outer_edge (ho : outer D a b c) (n : x ≠ y)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) : rim D x y := by
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> subst x y <;> try contradiction
  · exact ⟨c,ho⟩
  · refine ⟨b,?_⟩
    unfold outer face contains at ho ⊢
    simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
    exact ho
  · refine ⟨c,?_⟩
    unfold outer face contains at ho ⊢
    simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
    exact ho
  · refine ⟨a,?_⟩
    unfold outer face contains at ho ⊢
    simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
    exact ho
  · refine ⟨b,?_⟩
    unfold outer face contains at ho ⊢
    simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
    exact ho
  · refine ⟨a,?_⟩
    unfold outer face contains at ho ⊢
    simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
    exact ho

structure Step (D E : Ball.Complex V) (t : Tet V) (a b c d : V) : Prop where
  blocks : E.blocks = insert t D.blocks
  fresh : t ∉ D.blocks
  old : outer D a b c
  loc : Set.range t = {a,b,c,d}
  pair : ∀ x y, x ≠ y → contains t x y → ∀ w ∈ D.blocks, contains w x y → rim D x y
  shared : ∀ x y z, face D x y z → Triple t x y z →
    (x ∈ ({a,b,c} : Set V) ∧ y ∈ ({a,b,c} : Set V) ∧ z ∈ ({a,b,c} : Set V)) ∨
    (Ball.inner E a b ∧ x ∈ ({a,b,d} : Set V) ∧ y ∈ ({a,b,d} : Set V) ∧ z ∈ ({a,b,d} : Set V))

theorem Step.cap (ho : outer D a b c) (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) :
    Step D E t a b c d := by
  refine ⟨hb,fun ht => fresh t ht (by rw [hr];simp),ho,hr,?_,?_⟩
  · intro x y n h s hs hs'
    unfold contains at h hs'
    have hne := fresh s hs
    rw [hr] at h
    apply outer_edge ho n <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at * <;> grind
  · rintro x y z ⟨_,_,_,s,hs,⟨sx,sy⟩,sz⟩ ht
    have hne := fresh s hs
    left
    unfold Triple contains at ht
    rw [hr] at ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
    grind

theorem Step.hinge (hc : outer D a b c) (hd : outer D a b d)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s c d)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d})
    (sealed : Ball.inner E a b) : Step D E t a b c d := by
  refine ⟨hb,fun ht => fresh t ht (by unfold contains;rw [hr];simp),hc,hr,?_,?_⟩
  · intro x y n h s hs hs'
    have hne := fresh s hs
    unfold contains at h hs' hne
    rw [hr] at h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    by_cases h : d ∈ Set.range s
    · apply outer_edge hd n <;> grind
    · apply outer_edge hc n <;> grind
  · rintro x y z ⟨_,_,_,s,hs,⟨sx,sy⟩,sz⟩ ht
    have hne := fresh s hs
    unfold Triple contains at ht
    unfold contains at hne
    rw [hr] at ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
    grind

namespace Step
variable (s : Step D E t a b c d)
include s

theorem mem (hs : x ∈ Set.range t) : ∃ w ∈ E.blocks, x ∈ Set.range w :=
  ⟨t,by rw [s.blocks]; exact mem_insert_self _ _,hs⟩

theorem sub : D.blocks ⊆ E.blocks := by rw [s.blocks]; exact subset_insert _ _

theorem face_old (hn : ¬contains t x y) (hf : face E x y z) : face D x y z := by
  obtain ⟨h₁,h₂,h₃,w,hw,hc,hz⟩ := hf
  rw [s.blocks,mem_insert] at hw
  exact ⟨h₁,h₂,h₃,w,hw.resolve_left (fun e => hn (e ▸ hc)),hc,hz⟩

theorem face_up (hf : face D x y z) : face E x y z := by
  obtain ⟨h₁,h₂,h₃,w,hw,hc,hz⟩ := hf
  exact ⟨h₁,h₂,h₃,w,s.sub hw,hc,hz⟩

theorem outer_up (hn : ¬Triple t x y z) (hf : outer D x y z) : outer E x y z := by
  obtain ⟨hf,w,⟨hw,hc,hz⟩,hu⟩ := hf
  refine ⟨s.face_up hf,w,⟨s.sub hw,hc,hz⟩,?_⟩
  rintro r ⟨hr,hh,hk⟩
  rw [s.blocks,mem_insert] at hr
  exact hu r ⟨hr.resolve_left (fun e => hn (e ▸ (show Triple r x y z from ⟨hh,hk⟩))),hh,hk⟩

theorem face_down (hn : ¬Triple t x y z) (hf : face E x y z) : face D x y z := by
  obtain ⟨h₁,h₂,h₃,w,hw,hc,hz⟩ := hf
  rw [s.blocks,mem_insert] at hw
  exact ⟨h₁,h₂,h₃,w,hw.resolve_left
    (fun e => hn (e ▸ (show Triple w x y z from ⟨hc,hz⟩))),hc,hz⟩

theorem inner_up (hi : Ball.inner D x y) :
    ¬contains t x y ∧ Ball.inner E x y := by
  obtain ⟨n,⟨w,hw,hc⟩,h⟩ := hi
  have hn : ¬contains t x y := fun he => h (s.pair _ _ n he w hw hc)
  refine ⟨hn,n,⟨w,s.sub hw,hc⟩,?_⟩
  rintro ⟨z,hf,u,⟨hu,hh,hz⟩,uniq⟩
  apply h
  rw [s.blocks,mem_insert] at hu
  refine ⟨z,s.face_old hn hf,u,⟨hu.resolve_left (fun e => hn (e ▸ hh)),hh,hz⟩,?_⟩
  rintro r ⟨hr,hh,hz⟩
  exact uniq r ⟨s.sub hr,hh,hz⟩

theorem face_of_internal (hf : face E x y z) (hn : ¬outer E x y z) : face D x y z := by
  by_contra hh
  have ht : Triple t x y z := Classical.byContradiction fun h => hh (s.face_down h hf)
  apply hn
  refine ⟨hf,t,⟨by rw [s.blocks];exact mem_insert_self _ _,ht.1,ht.2⟩,?_⟩
  rintro r ⟨hr,hc,hz⟩
  rw [s.blocks,mem_insert] at hr
  exact hr.resolve_right (fun h => hh ⟨hf.1,hf.2.1,hf.2.2.1,r,h,hc,hz⟩)
end Step

end CFMP7.Winding.Relative
