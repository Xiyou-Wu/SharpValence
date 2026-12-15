import Lean_Code.Proofs.Quant.Program

/-! Agreement and disjointness of all physical contributions, including
the case of a zero incoming share retained at a common virtual apex. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball
variable {V W X : Type} {D : Ball.Complex V} {E : Ball.Complex W}

namespace Ray
variable {r s : Ray D} {a b u v : Bool}

theorem diff (r : Ray D) : r.c ≠ r.d := (r.faces false).1.1

theorem end_inj (r : Ray D) : Function.Injective r.endAt := by
  intro u v h
  cases u <;> cases v <;> simp [endAt,r.diff,r.diff.symm] at *

theorem common (hne : r.edge ≠ s.edge) (hc : r.c = s.c)
    (hh : r.endAt a = s.endAt b) : a = false ∧ b = false := by
  have hd : r.d ≠ s.d := fun he => hne (by simp [edge,hc,he])
  have he : r.d ≠ s.c := hc ▸ r.diff.symm
  have hf : r.c ≠ s.d := hc.symm ▸ s.diff
  cases a <;> cases b <;> simp [endAt,hd,he,hf] at *

theorem apex_le (r : Ray D) (u) : r.apex u ≤ r.last := by cases u <;> simp [apex]

theorem apex_inj (r : Ray D) : Function.Injective r.apex := by
  have hp : r.last ≠ 0 := by unfold last; have := r.short; omega
  intro u v h
  cases u <;> cases v <;> simp [apex,hp,hp.symm] at *

theorem ext {r s : Ray D} (hc : r.c = s.c) (hd : r.d = s.d)
    (hf : ∀ b, r.side b = s.side b) : r = s := by
  have he := funext hf
  cases r; cases s; congr

theorem tri_inj (r : Ray D) : Function.Injective r.tri := by
  intro u v h
  have mem : r.side u ∈ r.tri v := h ▸ (by simp [tri] : r.side u ∈ r.tri u)
  simp [tri,(r.faces u).1.2.1.symm,(r.faces u).1.2.2.1.symm] at mem
  exact r.inj mem

end Ray

namespace Program
variable {p : Program X} {r : X → Ray D} {inc : V ↪ W} (s : Track D E inc)
variable {x y : p.Ticket}

theorem ban_free (h : p.Realizes r) {x : p.Ticket} {u}
    (hi : x.slot = (r x.parent).apex u) : ¬ p.ban x.parent u :=
  x.ok u (hi.trans (apex_eq h _ _))

theorem shared (h : p.Realizes r) (hne : (r x.parent).edge ≠ (r y.parent).edge)
    {u v} (hi : x.slot = (r x.parent).apex u) (hj : y.slot = (r y.parent).apex v)
    (ht : (r x.parent).tri u = (r y.parent).tri v) :
    p.junction x.parent y.parent u v ∧ (r x.parent).c = (r y.parent).c := by
  rcases h.meet _ _ _ _ hne ht with hh|hh|hh|hh
  · exact ⟨hh.1,hh.2.1⟩
  · exact (ban_free h hi hh.1).elim
  · exact (ban_free h hi hh.1).elim
  · exact (ban_free h hj hh.1).elim

theorem new_disjoint (h : p.Realizes r)
    (he : s.pt (r x.parent) x.slot = s.pt (r y.parent) y.slot) :
    p.flow x.parent = p.flow y.parent := by
  by_cases hn : (r x.parent).edge = (r y.parent).edge
  · exact (h.edge _ _ hn).2.2.1
  obtain ⟨u,v,hi,hj,ht⟩ := (s.collision _ _ _ _ (limit h x) (limit h y) he).resolve_left hn
  exact (shared h hn hi hj ht).1.2.1

theorem same_parent (h : p.Realizes r) (e : r x.parent = r y.parent)
    (hb : x.role = y.role) (hi : x.slot = y.slot) :
    draw s p r x = draw s p r y ∧ p.next.Agrees x y := by
  obtain ⟨_,hs,hc,hd,hm⟩ := h.edge _ _ (congrArg Ray.edge e)
  have hl := (h.length x.parent).symm.trans ((congrArg Ray.last e).trans (h.length _))
  refine ⟨by simp [draw,e,hb,hi],Or.inl ⟨hs,hb,hi⟩,hc,by simp [next,hd,hb],?_⟩
  simp [next,hm,hb,hi,hl]

theorem apex_unmarked (h : p.Realizes r) {x : p.Ticket} {u}
    (hi : x.slot = (r x.parent).apex u) : p.next.mark x = fun _ _ => False := by
  have hp : 2 ≤ p.last x.parent := by
    rw [← h.length]
    unfold Ray.last
    have := (r x.parent).short
    omega
  rw [apex_eq h] at hi
  funext v b
  apply propext
  simp only [next,iff_false]
  rintro ⟨_,_,hh⟩
  cases u <;> cases v <;> simp [tip,StepTo] at hi hh <;> omega

theorem at_junction (h : p.Realizes r) (hne : (r x.parent).edge ≠ (r y.parent).edge)
    (he : (r x.parent).endAt x.role = (r y.parent).endAt y.role)
    {u v} (hi : x.slot = (r x.parent).apex u) (hj : y.slot = (r y.parent).apex v)
    (ht : (r x.parent).tri u = (r y.parent).tri v)
    (hp : s.pt (r x.parent) x.slot = s.pt (r y.parent) y.slot) :
    draw s p r x = draw s p r y ∧ p.next.Agrees x y := by
  obtain ⟨hjunc,hc⟩ := shared h hne hi hj ht
  obtain ⟨hx,hy⟩ := Ray.common hne hc he
  refine ⟨?_,Or.inr ⟨hx,hy,u,v,hi.trans (apex_eq h _ _),hj.trans (apex_eq h _ _),hjunc⟩,
    hjunc.2.1,by simp [next,hx,hy,hjunc.2.2.1],(apex_unmarked h hi).trans (apex_unmarked h hj).symm⟩
  apply Ray.ext
  · rw [draw_first s h,draw_first s h,he]
  · rw [draw_second s h,draw_second s h,hp]
  obtain ⟨l,r'⟩ := s.opposite _ _ _ _ _ _ hne ht he
  rw [hjunc.1,Bool.not_not] at r'
  rw [hjunc.1] at l hj
  intro b
  unfold draw
  rw [hi,hj]
  cases u <;> cases b <;> first | exact l | exact r'

theorem new_edge (h : p.Realizes r) (he : (draw s p r x).edge = (draw s p r y).edge) :
    draw s p r x = draw s p r y ∧ p.next.Agrees x y := by
  rw [Ray.edge,Ray.edge,draw_first s h,draw_first s h,draw_second s h,draw_second s h] at he
  have ne (z : p.Ticket) (v) : inc v ≠ s.pt (r z.parent) z.slot :=
    fun e => s.fresh _ _ (limit h z) ⟨_,e⟩
  have h₁ := he.subset (Set.mem_insert _ _)
  have h₂ := he.subset (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h₁ h₂
  have hf := inc.injective (h₁.resolve_right (ne y _))
  have hp := h₂.resolve_left (ne x _).symm
  by_cases hn : (r x.parent).edge = (r y.parent).edge
  · have er := (h.edge _ _ hn).1
    rw [er] at hf hp
    exact same_parent s h er ((r y.parent).end_inj hf)
      (s.distinct _ _ _ (er ▸ limit h x) (limit h y) hp)
  obtain ⟨u,v,hi,hj,ht⟩ := (s.collision _ _ _ _ (limit h x) (limit h y) hp).resolve_left hn
  exact at_junction s h hn hf hi hj ht hp

end Program
end CFMPA.Quant.Physical
