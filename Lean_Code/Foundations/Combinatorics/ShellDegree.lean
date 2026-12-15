import Lean_Code.Foundations.Winding.ShellStep

/-! A one-face move introduces no inner edge. A two-face move introduces
exactly its named hinge, preserving every old inner edge and its degree. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset Winding.Relative
open scoped Classical

inductive ShellDegree {V : Type} : Ball.Complex V → Prop
  | single {D : Ball.Complex V} {t : Tet V} (hb : D.blocks = {t}) : ShellDegree D
  | cap {D E : Ball.Complex V} {t : Tet V} {a b c d : V} (prev : ShellDegree D)
      (hf : outer D a b c) (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
      (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) : ShellDegree E
  | hinge {D E : Ball.Complex V} {t : Tet V} {a b c d : V} (prev : ShellDegree D)
      (hc : outer D a b c) (hd : outer D a b d)
      (fresh : ∀ s ∈ D.blocks, ¬ contains s c d)
      (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d})
      (sealed : Ball.inner E a b) (h7 : 7 ≤ valence E a b) : ShellDegree E

namespace ShellDegree
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {x y z a b c d : V}

theorem shell (s : ShellDegree D) : Shellable D := by
  induction s with
  | single hb => exact .single hb
  | cap _ hf fresh hb hr ih => exact .cap ih hf fresh hb hr
  | hinge _ hc hd fresh hb hr hs _ ih => exact .hinge ih hc hd fresh hb hr hs

theorem preserved (s : Step D E t a b c d) (hi : Ball.inner D x y) :
    Ball.inner E x y ∧ valence E x y = valence D x y := by
  obtain ⟨hn,hu⟩ := s.inner_up hi
  refine ⟨hu,?_⟩
  simp [valence,s.blocks,filter_insert,hn]

theorem sealed_degree (s : Step D E t a b c d) :
    valence E a b = valence D a b + 1 := by
  have ht : contains t a b := by unfold contains; rw [s.loc]; simp
  have hn : t ∉ D.blocks.filter (fun w => contains w a b) :=
    fun h => s.fresh (mem_filter.mp h).1
  unfold valence
  rw [s.blocks,filter_insert,if_pos ht,card_insert_of_notMem hn]

theorem inner_before (s : Step D E t a b c d) (hi : Ball.inner E x y)
    (hn : ¬contains t x y) : Ball.inner D x y := by
  obtain ⟨n,⟨w,hw,hc⟩,hr⟩ := hi
  rw [s.blocks,mem_insert] at hw
  refine ⟨n,⟨w,hw.resolve_left (fun h => hn (h ▸ hc)),hc⟩,?_⟩
  rintro ⟨z,hz⟩
  exact hr ⟨z,s.outer_up (fun h => hn h.1) hz⟩

private theorem exposed (s : Step D E t a b c d) (ht : Triple t x y z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hf : ∀ w ∈ D.blocks, ¬Triple w x y z) : outer E x y z := by
  have hw : t ∈ E.blocks := by rw [s.blocks]; exact mem_insert_self _ _
  refine ⟨⟨xy,xz,yz,t,hw,ht⟩,t,⟨hw,ht⟩,?_⟩
  rintro w ⟨h,h'⟩
  rw [s.blocks,mem_insert] at h
  exact h.resolve_right (fun k => hf w k h')

theorem new_edge (s : Step D E t a b c d) (fresh : ∀ w ∈ D.blocks, ¬ contains w c d)
    (ad : a ≠ d) (bd : b ≠ d) (hi : Ball.inner E x y) (hc : contains t x y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨ab,ac,bc,w,hw,⟨wa,wb⟩,wc⟩ := s.old.1
  have cd : c ≠ d := fun h => fresh _ hw ⟨wc,h ▸ wc⟩
  have hd : outer E a c d := exposed s (by unfold Triple contains; rw [s.loc]; simp)
    ac ad cd (fun r hr h => fresh _ hr ⟨h.1.2,h.2⟩)
  have he : outer E b c d := exposed s (by unfold Triple contains; rw [s.loc]; simp)
    bc bd cd (fun r hr h => fresh _ hr ⟨h.1.2,h.2⟩)
  have nx := hi.1
  have h₁ (h : x = a ∨ x = c ∨ x = d) (g : y = a ∨ y = c ∨ y = d) : False :=
    hi.2.2 (outer_edge hd nx h g)
  have h₂ (h : x = b ∨ x = c ∨ x = d) (g : y = b ∨ y = c ∨ y = d) : False :=
    hi.2.2 (outer_edge he nx h g)
  unfold contains at hc
  rw [s.loc] at hc
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
  grind

theorem cap_inner (s : Step D E t a b c d) (fresh : ∀ w ∈ D.blocks, d ∉ Set.range w)
    (hi : Ball.inner E x y) : Ball.inner D x y := by
  apply inner_before s hi
  intro hc
  obtain ⟨ab,_,_,w,hw,⟨wa,wb⟩,_⟩ := s.old.1
  have ad : a ≠ d := fun h => fresh _ hw (h ▸ wa)
  have bd : b ≠ d := fun h => fresh _ hw (h ▸ wb)
  have ho : outer E a b d := exposed s (by unfold Triple contains; rw [s.loc]; simp)
    ab ad bd (fun r hr h => fresh _ hr h.2)
  have hn := new_edge s (fun r hr h => fresh _ hr h.2) ad bd hi hc
  exact hi.2.2 (outer_edge ho hi.1 (by tauto) (by tauto))

theorem high (s : ShellDegree D) : ∀ x y, Ball.inner D x y → 7 ≤ valence D x y := by
  induction s with
  | @single D t hb =>
    rintro x y ⟨n,⟨w,hw,hc⟩,hr⟩
    obtain ⟨z,_,hf⟩ := oriented_corner hw n hc
    obtain ⟨r,hk,hh⟩ := hf.2.2.2
    exfalso
    apply hr
    refine ⟨z,hf,r,⟨hk,hh⟩,?_⟩
    rintro k ⟨hk',_⟩
    rw [hb,mem_singleton] at hk hk'
    exact hk'.trans hk.symm
  | cap _ hf fresh hb hr ih =>
    intro x y hi
    have s := Step.cap hf fresh hb hr
    have h := cap_inner s fresh hi
    rw [(preserved s h).2]
    exact ih x y h
  | @hinge D E t a b c d _ hc hd fresh hb hr hs h7 ih =>
    intro x y hi
    have s := Step.hinge hc hd fresh hb hr hs
    by_cases h : contains t x y
    · rcases new_edge s fresh hd.1.2.1 hd.1.2.2.1 hi h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h7
      · have hs' : valence E x y = valence E y x := by
          unfold valence
          congr 1
          ext w
          simp [contains,and_comm]
        rwa [hs']
    have h' := inner_before s hi h
    rw [(preserved s h').2]
    exact ih x y h'

end ShellDegree
end CFMP7.Combinatorics

