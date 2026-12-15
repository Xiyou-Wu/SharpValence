import Lean_Code.Foundations.Winding.ShellStep

/-! Exactness on the boundary of a shellable ball. A new simplex has a
primitive given by the star of d. Its coboundary on all six edges defines
the missing value at a sealed edge. The old primitive then differs from the
local one by a constant on the overlap. -/
noncomputable section
namespace CFMP7.Winding.Radii
open Ball Finset Combinatorics Relative
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {x y z a b c d : V}

def ExactRim (D : Ball.Complex V) := ∀ (G : Type) [AddCommGroup G] (ω : V → V → G),
  (∀ x y, ω y x = -ω x y) → (∀ x, ω x x = 0) →
  (∀ x y z, outer D x y z → ω x y + ω y z = ω x z) →
  ∃ p : V → G, ∀ x y, rim D x y → p y - p x = ω x y

namespace ExactRim

private theorem reverse (h : rim E b a) : rim E a b := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  unfold outer face contains at hz ⊢
  simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hz ⊢
  exact hz

private theorem triangle {G : Type} [AddCommGroup G] (ω : V → V → G)
    (hs : ∀ x y, ω y x = -ω x y) (hd : ∀ x, ω x x = 0)
    (hc : ∀ x y z, outer E x y z → ω x y + ω y z = ω x z)
    (localTri : x ≠ d → y ≠ d → outer E x y d) :
    ω d y - ω d x = ω x y := by
  by_cases hx : x = d
  · rw [hx,hd,sub_zero]
  by_cases hy : y = d
  · rw [hy,hd,zero_sub,hs d x]
  have h := hc _ _ _ (localTri hx hy)
  rw [hs d y,hs d x] at h
  rw [← sub_eq_of_eq_add h.symm]
  abel

theorem single (hb : D.blocks = {t}) : ExactRim D := by
  intro G _ ω hs hd hc
  refine ⟨ω (t 0),?_⟩
  rintro x y ⟨z,hz⟩
  apply triangle ω hs hd hc
  intro hx hy
  obtain ⟨xy,_,_,w,hw,hh,_⟩ := hz.1
  rw [hb,mem_singleton] at hw
  subst w
  have ht : t ∈ D.blocks := by rw [hb]; simp
  refine ⟨⟨xy,hx,hy,t,ht,hh,⟨0,rfl⟩⟩,t,⟨ht,hh,⟨0,rfl⟩⟩,?_⟩
  rintro r ⟨hr,_⟩
  rwa [hb,mem_singleton] at hr

private theorem cone (s : Step D E t a b c d)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) (he : rim E x y)
    (ht : contains t x y) (hx : x ≠ d) (hy : y ≠ d) : outer E x y d := by
  have hd : d ∈ Set.range t := by rw [s.loc]; simp
  have hm : t ∈ E.blocks := by rw [s.blocks]; simp
  have n := he.choose_spec.1.1
  refine ⟨⟨n,hx,hy,t,hm,ht,hd⟩,t,⟨hm,ht,hd⟩,?_⟩
  rintro w ⟨hw,hh,hw'⟩
  rw [s.blocks,mem_insert] at hw
  apply hw.resolve_right
  intro hw
  have hf : face D x y d := ⟨n,hx,hy,w,hw,hh,hw'⟩
  rcases s.shared x y d hf ⟨ht,hd⟩ with ⟨_,_,u⟩|⟨hi,h1,h2,_⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u
    grind
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h1 h2
  have hm : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by grind
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hi.2.2 he
  exact hi.2.2 (reverse he)

theorem grow (s : Step D E t a b c d) (ih : ExactRim D)
    (extra : outer D a b d ∨ ∀ w ∈ D.blocks, d ∉ Set.range w)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) : ExactRim E := by
  intro G _ ω hs hd hc
  let v := ω d
  let α := fun x y => if contains t x y then v y - v x else ω x y
  have matchE (x y) (he : rim E x y) : α x y = ω x y := by
    unfold α
    split
    next ht => exact triangle _ hs hd hc (cone s ad bd cd he ht)
    rfl
  have sym (x y) : α y x = -α x y := by
    have hh : contains t y x ↔ contains t x y := and_comm
    simp only [α,hh,hs x y]
    split <;> abel
  have diag (x) : α x x = 0 := by simp [α,hd]
  have clos (x y z) (ho : outer D x y z) : α x y + α y z = α x z := by
    by_cases h : Triple t x y z
    · have h1 : contains t x z := ⟨h.1.1,h.2⟩
      have h2 : contains t y z := ⟨h.1.2,h.2⟩
      simp only [α,if_pos h.1,if_pos h1,if_pos h2]
      abel
    have he := s.outer_up h ho
    have h1 : rim E x z := outer_edge he he.1.2.1 (by tauto) (by tauto)
    have h2 : rim E y z := outer_edge he he.1.2.2.1 (by tauto) (by tauto)
    rw [matchE _ _ ⟨z,he⟩,matchE _ _ h1,matchE _ _ h2]
    exact hc _ _ _ he
  obtain ⟨p,hp⟩ := ih G α sym diag clos
  let q := fun x => if x ∈ Set.range t then p a + (v x - v a) else p x
  have eq (x) (hx : ∃ w ∈ D.blocks, x ∈ Set.range w) : q x = p x := by
    unfold q
    split
    next ht =>
      by_cases ha : x = a
      · simp [ha]
      have hr : rim D a x := by
        rw [s.loc] at ht
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
        by_cases he : x = d
        · obtain ⟨w,hw,h⟩ := hx
          have ho := extra.resolve_right (fun k => k _ hw (he ▸ h))
          exact outer_edge ho (Ne.symm ha) (by tauto) (by tauto)
        exact outer_edge s.old (Ne.symm ha) (by tauto) (by tauto)
      have hh := hp _ _ hr
      have ht' : contains t a x := ⟨by rw [s.loc];simp,ht⟩
      rw [show α a x = v x - v a from if_pos ht'] at hh
      rw [← hh]
      abel
    rfl
  refine ⟨q,?_⟩
  intro x y he
  rw [← matchE x y he]
  by_cases ht : contains t x y
  · simp only [q,α,if_pos ht.1,if_pos ht.2,if_pos ht]
    abel
  obtain ⟨z,hz⟩ := he
  obtain ⟨w,hw,hh,_⟩ := (s.face_old ht hz.1).2.2.2
  have hr : rim D x y := by
    by_contra hn
    exact (s.inner_up ⟨hz.1.1,⟨_,hw,hh⟩,hn⟩).2.2.2 ⟨z,hz⟩
  rw [eq x ⟨_,hw,hh.1⟩,eq y ⟨_,hw,hh.2⟩,hp _ _ hr]

theorem of_shell (hs : Shellable D) : ExactRim D := by
  induction hs with
  | single hb => exact single hb
  | cap _ hf fresh hb hr ih =>
    obtain ⟨_,_,_,w,hw,⟨wa,wb⟩,wc⟩ := hf.1
    exact grow (Step.cap hf fresh hb hr) ih (.inr fresh)
      (fun h => fresh _ hw (h ▸ wa)) (fun h => fresh _ hw (h ▸ wb))
      (fun h => fresh _ hw (h ▸ wc))
  | hinge _ hc hd fresh hb hr hs ih =>
    obtain ⟨w,hw,_,wc⟩ := hc.1.2.2.2
    exact grow (Step.hinge hc hd fresh hb hr hs) ih (.inl hd) hd.1.2.1 hd.1.2.2.1
      (fun h => fresh _ hw ⟨wc,h ▸ wc⟩)

end ExactRim
end CFMP7.Winding.Radii

