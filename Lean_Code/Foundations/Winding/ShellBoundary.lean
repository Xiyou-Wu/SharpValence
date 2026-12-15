import Lean_Code.Foundations.Winding.ShellStep

/-! A label invariant on triangles of the boundary link is invariant
on the entire link. In a shell move collapse all visible local labels
to their common value before invoking induction on the old ball. -/
noncomputable section
namespace CFMP7.Winding.Radii
open Ball Finset Combinatorics Relative
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {x y z a b c d : V}

def LinkConstant (D : Ball.Complex V) := ∀ x (L : V → Prop),
  (∀ y z, outer D x y z → (L y ↔ L z)) →
    ∀ y z, rim D x y → rim D x z → (L y ↔ L z)

namespace LinkConstant

theorem single (hb : D.blocks = {t}) : LinkConstant D := by
  rintro x L h y z ⟨_,⟨xy,_,_,s,hs,hh,_⟩,_⟩ ⟨_,⟨xz,_,_,w,hw,hh',_⟩,_⟩
  by_cases yz : y = z
  · rw [yz]
  rw [hb,mem_singleton] at hs hw
  subst s w
  have ht : t ∈ D.blocks := by rw [hb]; simp
  apply h
  refine ⟨⟨xy,xz,yz,t,ht,hh,hh'.2⟩,t,⟨ht,hh,hh'.2⟩,?_⟩
  rintro r ⟨hr,_⟩
  rwa [hb,mem_singleton] at hr

private theorem pivot (s : Step D E t a b c d)
    (extra : outer D a b d ∨ ∀ w ∈ D.blocks, d ∉ Set.range w)
    (hx : x ∈ Set.range t) (old : ∃ w ∈ D.blocks, x ∈ Set.range w) :
    ∃ y, y ∈ Set.range t ∧ rim D x y := by
  have ta : a ∈ Set.range t := by rw [s.loc]; simp
  have tb : b ∈ Set.range t := by rw [s.loc]; simp
  rw [s.loc] at hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  obtain ⟨ab,ac,_,_⟩ := s.old.1
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨_,tb,c,s.old⟩
  · exact ⟨_,ta,outer_edge s.old ab.symm (by tauto) (by tauto)⟩
  · exact ⟨_,ta,outer_edge s.old ac.symm (by tauto) (by tauto)⟩
  obtain ⟨w,hw,hm⟩ := old
  have ho := extra.resolve_right (fun k => k _ hw hm)
  exact ⟨_,ta,outer_edge ho ho.1.2.1.symm (by tauto) (by tauto)⟩

private theorem grow (s : Step D E t a b c d) (ih : LinkConstant D)
    (extra : outer D a b d ∨ ∀ w ∈ D.blocks, d ∉ Set.range w)
    (localEq : ∀ x (L : V → Prop), (∀ y z, outer E x y z → (L y ↔ L z)) →
      ∀ y z, rim E x y → rim E x z → contains t x y → contains t x z → (L y ↔ L z)) :
    LinkConstant E := by
  intro x L h
  let common := ∃ y, rim E x y ∧ contains t x y ∧ L y
  let M := fun y => if contains t x y then common else L y
  have same (y) (hy : rim E x y) : M y ↔ L y := by
    unfold M
    split
    next ht =>
      exact ⟨fun ⟨z,hz,hk,hz'⟩ => (localEq x L h z y hz hy hk ht).mp hz',
        fun h' => ⟨y,hy,ht,h'⟩⟩
    exact .rfl
  have oldrule (y z) (ho : outer D x y z) : M y ↔ M z := by
    by_cases ht : Triple t x y z
    · have h' : contains t x z := ⟨ht.1.1,ht.2⟩
      simp [M,ht.1,h']
    have he := s.outer_up ht ho
    exact (same y ⟨z,he⟩).trans ((h y z he).trans (same z
      (outer_edge he he.1.2.1 (by tauto) (by tauto))).symm)
  have of_new (y) (hy : rim E x y) (hn : ¬contains t x y) :
      ∃ w ∈ D.blocks, contains w x y := by
    obtain ⟨z,hz⟩ := hy
    obtain ⟨w,hw,hh,_⟩ := (s.face_old hn hz.1).2.2.2
    exact ⟨_,hw,hh⟩
  intro y z hy hz
  by_cases old : ∃ w ∈ D.blocks, x ∈ Set.range w
  · have pull (y) (hy : rim E x y) : ∃ u, rim D x u ∧ (M u ↔ L y) := by
      by_cases ht : contains t x y
      · obtain ⟨u,hu,hr⟩ := pivot s extra ht.1 old
        have htu : contains t x u := ⟨ht.1,hu⟩
        exact ⟨u,hr,Iff.trans (by simp [M,htu,ht]) (same y hy)⟩
      refine ⟨y,?_,same y hy⟩
      by_contra hn
      exact (s.inner_up ⟨hy.choose_spec.1.1,of_new y hy ht,hn⟩).2.2.2 hy
    obtain ⟨u,hu,eu⟩ := pull y hy
    obtain ⟨v,hv,ev⟩ := pull z hz
    exact eu.symm.trans ((ih _ M oldrule _ _ hu hv).trans ev)
  have ht (y) (hy : rim E x y) : contains t x y := by
    by_contra hn
    obtain ⟨w,hw,hh⟩ := of_new y hy hn
    exact old ⟨_,hw,hh.1⟩
  exact localEq _ _ h _ _ hy hz (ht _ hy) (ht _ hz)

private theorem exposed (s : Step D E t a b c d) (ht : Triple t x y z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hf : ∀ w ∈ D.blocks, ¬Triple w x y z) : outer E x y z := by
  have hw : t ∈ E.blocks := by rw [s.blocks]; exact mem_insert_self _ _
  refine ⟨⟨xy,xz,yz,t,hw,ht⟩,t,⟨hw,ht⟩,?_⟩
  rintro w ⟨h,h'⟩
  rw [s.blocks,mem_insert] at h
  exact h.resolve_right (fun k => hf w k h')

private theorem swap (h : outer E a b c) : outer E b a c := by
  unfold outer face contains at h ⊢
  simp only [and_assoc,and_left_comm,and_comm,ne_comm] at h ⊢
  exact h

private theorem rot (h : outer E a b c) : outer E c a b := by
  unfold outer face contains at h ⊢
  simp only [and_assoc,and_left_comm,and_comm,ne_comm] at h ⊢
  exact h

private theorem sym (h : rim E a b) : rim E b a := ⟨_,swap h.choose_spec⟩

private theorem local_move (s : Step D E t a b c d)
    (fresh : ∀ w ∈ D.blocks, ¬ contains w c d) (ad : a ≠ d) (bd : b ≠ d)
    (last : outer E a b d ∨ Ball.inner E a b)
    (x : V) (L : V → Prop) (h : ∀ y z, outer E x y z → (L y ↔ L z))
    (y z : V) (hy : rim E x y) (hz : rim E x z)
    (ht : contains t x y) (hr : contains t x z) : L y ↔ L z := by
  obtain ⟨_,ac,bc,w,hw,_,wc⟩ := s.old.1
  have cd : c ≠ d := fun h => fresh _ hw ⟨wc,h ▸ wc⟩
  have ha : outer E a c d := exposed s (by unfold Triple contains; rw [s.loc]; simp)
    ac ad cd (fun r hr h => fresh _ hr ⟨h.1.2,h.2⟩)
  have hb : outer E b c d := exposed s (by unfold Triple contains; rw [s.loc]; simp)
    bc bd cd (fun r hr h => fresh _ hr ⟨h.1.2,h.2⟩)
  have xy := hy.choose_spec.1.1
  have xz := hz.choose_spec.1.1
  unfold contains at ht hr
  rw [s.loc] at ht hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht hr
  rcases ht.1 with h₁|h₁|h₁|h₁ <;> subst x
  · have eq := h _ _ ha
    rcases last with last|last
    · have eq' := h _ _ last
      grind
    have yb : y ≠ b := fun e => last.2.2 (e ▸ hy)
    have zb : z ≠ b := fun e => last.2.2 (e ▸ hz)
    grind
  · have eq := h _ _ hb
    rcases last with last|last
    · have eq' := h _ _ (swap last)
      grind
    have ya : y ≠ a := fun e => last.2.2 (e ▸ sym hy)
    have za : z ≠ a := fun e => last.2.2 (e ▸ sym hz)
    grind
  · have eq := h _ _ (swap ha)
    have eq' := h _ _ (swap hb)
    grind
  · have eq := h _ _ (rot ha)
    have eq' := h _ _ (rot hb)
    grind

theorem of_shell (hs : Shellable D) : LinkConstant D := by
  induction hs with
  | single hb => exact single hb
  | @cap D E t a b c d _ hf fresh hb hr ih =>
    have s := Step.cap hf fresh hb hr
    obtain ⟨ab,_,_,w,hw,⟨wa,wb⟩,_⟩ := hf.1
    have ad : a ≠ d := fun h => fresh _ hw (h ▸ wa)
    have bd : b ≠ d := fun h => fresh _ hw (h ▸ wb)
    have ho : outer E a b d := exposed s (by unfold Triple contains; rw [s.loc]; simp)
      ab ad bd (fun r hr h => fresh _ hr h.2)
    exact grow s ih (.inr fresh)
      (local_move s (fun w hw h => fresh w hw h.2) ad bd (.inl ho))
  | hinge _ hc hd fresh hb hr hs ih =>
    have s := Step.hinge hc hd fresh hb hr hs
    exact grow s ih (.inl hd)
      (local_move s fresh hd.1.2.1 hd.1.2.2.1 (.inr hs))

end LinkConstant
end CFMP7.Winding.Radii

