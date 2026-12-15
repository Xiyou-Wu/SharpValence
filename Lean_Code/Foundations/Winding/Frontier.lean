import Lean_Code.Foundations.Winding.RimRegularity

/-! R2. Every proper nonempty subfamily of boundary triangles has a
free directed edge. Following along its boundary gives three distinct
directed edges. -/
namespace CFMP7.Winding.Radii
open Finset Ball
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z a b c : V}
  {F : Finset (Tri V)}

def arcIn (F : Finset (Tri V)) (x y : V) := ∃ z, Wedge F x y z

def exposed (F : Finset (Tri V)) (x y : V) := arcIn F x y ∧ ¬arcIn F y x

def LinkedRim (D : Ball.Complex V) := ∀ P : V → Prop,
  (∀ a b, rim D a b → (P a ↔ P b)) → ∀ a b, P a → P b

theorem wedge_on (hf : F ⊆ surface D) (hw : Wedge F x y z) : Facet D x y z := by
  obtain ⟨i,hi,hw⟩ := hw
  exact surface_wedge.mp ⟨i,hf hi,hw⟩

theorem turn_arc (hf : F ⊆ surface D) (hr : RegularRim D)
    (h : Facet D x y z) (ha : arcIn F x y) : arcIn F z x := by
  obtain ⟨w,hw⟩ := ha
  obtain rfl := hr _ _ _ _ h (wedge_on hf hw)
  exact ⟨_,hw.rotate.rotate⟩

theorem fan_arc (hf : F ⊆ surface D) (hr : RegularRim D) (hc : FanConnected D)
    (hs : ∀ i j, arcIn F i j → arcIn F j i) (ha : arcIn F x y) (hz : rim D x z) :
    arcIn F x z := by
  obtain ⟨n,h⟩ := hc x y z (wedge_on hf ha.choose_spec).left hz
  clear hz
  induction h with
  | start => exact ha
  | next _ h ih => exact hs _ _ (turn_arc hf hr h ih)

theorem exposed_next (hf : F ⊆ surface D) (hr : RegularRim D) (hc : FanConnected D)
    (h : exposed F x y) : ∃ z, exposed F y z := by
  obtain ⟨z,hz⟩ := h.1
  have ho := wedge_on hf hz
  obtain ⟨n,hs⟩ := hc y x z ho.rotate.right ho.rotate.left
  obtain ⟨i,j,hi,h1,h2⟩ := hs.crossing (fun i => ¬arcIn F y i) h.2 (fun hn => hn ⟨_,hz.rotate⟩)
  exact ⟨j,not_not.mp h2,fun hj => h1 (turn_arc hf hr hi.rotate (turn_arc hf hr hi.rotate.rotate hj))⟩

theorem exposed_exists (hf : F ⊆ surface D) (hr : RegularRim D) (hc : FanConnected D)
    (hl : LinkedRim D) (hn : F.Nonempty) (ho : ∃ t ∈ surface D, t ∉ F) :
    ∃ x y, exposed F x y := by
  by_contra hno
  have hs (i j : V) (h : arcIn F i j) : arcIn F j i := by
    by_contra hh
    exact hno ⟨i,j,h,hh⟩
  let P (x : V) := ∃ y, arcIn F x y
  have hp (x y : V) (h : rim D x y) : P x ↔ P y := by
    have hm : rim D y x := by
      unfold rim outer face contains at h ⊢
      simp only [and_assoc,and_left_comm,and_comm,ne_comm] at h ⊢
      exact h
    exact ⟨fun he => ⟨_,hs _ _ (fan_arc hf hr hc hs he.choose_spec h)⟩,
      fun he => ⟨_,hs _ _ (fan_arc hf hr hc hs he.choose_spec hm)⟩⟩
  obtain ⟨t,ht⟩ := hn
  obtain ⟨u,hu,hu'⟩ := ho
  have pt : P t.a := ⟨t.b,t.c,t,ht,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have pu := hl P hp t.a u.a pt
  have hw := (mem_surface.mp hu).1
  obtain ⟨w,v,hv,hv'⟩ := fan_arc hf hr hc hs pu.choose_spec hw.left
  have eq := hr _ _ _ _ hw (wedge_on hf ⟨v,hv,hv'⟩)
  subst w
  exact hu' ((surface_unique (hf hv) hu hv' (Or.inl ⟨rfl,rfl,rfl⟩)) ▸ hv)

end
end CFMP7.Winding.Radii
