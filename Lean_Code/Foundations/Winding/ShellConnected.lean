import Lean_Code.Foundations.Winding.ShellStep
import Lean_Code.Foundations.Combinatorics.Periphery

/-! Connectivity of the boundary edge graph is preserved by both moves.
Every vertex of the new tetrahedron lies on an exposed triangle containing
a fresh edge, so all four acquire the same label. -/
noncomputable section
namespace CFMP7.Winding.Radii
open Ball Finset Combinatorics Relative
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {x y z a b c d : V}

def ConstantRim (D : Ball.Complex V) := ∀ P : V → Prop,
  (∀ a b, rim D a b → (P a ↔ P b)) → ∀ x y, Used D x → Used D y → (P x ↔ P y)

private theorem local_const (ht : t ∈ E.blocks) (hc : c ∈ Set.range t)
    (hd : d ∈ Set.range t) (cd : c ≠ d)
    (uniq : ∀ s ∈ E.blocks, contains s c d → s = t)
    (P : V → Prop) (h : ∀ a b, rim E a b → (P a ↔ P b)) (hx : x ∈ Set.range t) :
    P c ↔ P x := by
  by_cases he : c = x
  · rw [he]
  by_cases e : x = d
  · subst x
    obtain ⟨z,_,hf⟩ := oriented_corner ht cd ⟨hc,hd⟩
    obtain ⟨w,hw,hh,hz⟩ := hf.2.2.2
    have eq := uniq w hw hh
    subst w
    exact h _ _ ⟨z,hf,t,⟨ht,hh,hz⟩,fun w hw => uniq w hw.1 hw.2.1⟩
  refine h _ _ ⟨d,⟨he,cd,e,t,ht,⟨hc,hx⟩,hd⟩,t,⟨ht,⟨hc,hx⟩,hd⟩,?_⟩
  exact fun w hw => uniq w hw.1 ⟨hw.2.1.1,hw.2.2⟩

private theorem extend_const (s : Step D E t a b c d) (ih : ConstantRim D)
    (fresh : ∀ w ∈ D.blocks, ¬ contains w c d) : ConstantRim E := by
  intro P h
  obtain ⟨w,hw,_,wc⟩ := s.old.1.2.2.2
  have cd : c ≠ d := fun e => fresh _ hw ⟨wc,e ▸ wc⟩
  have ht : t ∈ E.blocks := by rw [s.blocks]; simp
  have hc : c ∈ Set.range t := by rw [s.loc]; simp
  have hd : d ∈ Set.range t := by rw [s.loc]; simp
  have uniq (u) (hu : u ∈ E.blocks) (hh : contains u c d) : u = t := by
    rw [s.blocks,mem_insert] at hu
    exact hu.resolve_right (fun k => fresh u k hh)
  have of_t (x) (hx : x ∈ Set.range t) := local_const ht hc hd cd uniq P h hx
  have oldrule (x y) (hy : rim D x y) : P x ↔ P y := by
    by_cases hn : contains t x y
    · exact (of_t _ hn.1).symm.trans (of_t _ hn.2)
    exact h _ _ ⟨_,s.outer_up (fun k => hn k.1) hy.choose_spec⟩
  have allv (x) (hx : Used E x) : P c ↔ P x := by
    obtain ⟨u,hu,hh⟩ := hx
    rw [s.blocks,mem_insert] at hu
    rcases hu with rfl|hu
    · exact of_t _ hh
    exact ih _ oldrule _ _ ⟨_,hw,wc⟩ ⟨_,hu,hh⟩
  exact fun x y hx hy => (allv x hx).symm.trans (allv y hy)

theorem constant_rim (hs : Shellable D) : ConstantRim D := by
  induction hs with
  | @single D t hb =>
    rintro P h x y ⟨u,hu,hx⟩ ⟨w,hw,hy⟩
    rw [hb,mem_singleton] at hu hw
    subst u w
    have ht : t ∈ D.blocks := by rw [hb]; simp
    have cd := (D.simple _ ht).ne (by decide : (0:Fin 4) ≠ 1)
    have uniq (s) (hs : s ∈ D.blocks) (_ : contains s (t 0) (t 1)) : s = t := by
      rwa [hb,mem_singleton] at hs
    have eq (z) (hz : z ∈ Set.range t) := local_const ht ⟨0,rfl⟩ ⟨1,rfl⟩ cd uniq P h hz
    exact (eq x hx).symm.trans (eq y hy)
  | cap _ hf fresh hb hr ih =>
    exact extend_const (Step.cap hf fresh hb hr) ih (fun w hw h => fresh _ hw h.2)
  | hinge _ hc hd fresh hb hr hs ih =>
    exact extend_const (Step.hinge hc hd fresh hb hr hs) ih fresh

theorem rim_conn [Fintype V] (hs : Shellable D) (hq : Qualified D) :
    ∀ P : V → Prop, (∀ a b, rim D a b → (P a ↔ P b)) → ∀ a b, P a → P b := by
  have hv (x) : Used D x := by
    obtain ⟨_,_,⟨_,_,_,w,hw,hh,_⟩,_⟩ := hq.2.1 x
    exact ⟨_,hw,hh.1⟩
  exact fun P h a b => (constant_rim hs P h a b (hv a) (hv b)).mp

end CFMP7.Winding.Radii

