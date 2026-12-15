import Lean_Code.Proofs.Cover.DetourPlan
import Lean_Code.Proofs.Global.RimStep

/-! R2 §4. All layerwise refinements of a rim edge. A terminal
occurrence is realized by one actual trimmed edge (no extra split). -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}

open CFMPA.Quant.Axis CFMP7.Spec CFMP7.Descent.Rigidity CFMP7.Winding Filter Set
open scoped unitInterval
variable {J : Type} {n : V → V4} {t : J → Tile n} {A B : V}
namespace Address
variable (a : Address w V)


theorem can_choose {l : ℕ} {u v} (h : a.atRim l u v) : ∃ z, a.Can l u v z := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  let s := w.step l
  let g : Layers.Generation (w.stage l) (w.stage (l+1)) :=
    ⟨s.toLink,s.layer,s.full,s.done,s.left,s.right⟩
  obtain ⟨z,c,hz,xc,zc,yc,hx,hy⟩ := Poles.rim_step g h
  have fresh : a.code (l+1) z ∈ a.G l := by
    refine mem_sdiff.mpr ⟨a.mem.mpr ⟨_,rfl⟩,?_⟩
    intro he
    obtain ⟨u,hu⟩ := a.mem.mp he
    exact hz ⟨u,(a.code _).injective ((a.keep _ u).trans hu)⟩
  have ne : x ≠ y := h.choose_spec.1.1
  refine ⟨_,⟨fresh,_,_,_,?_,a.keep l x,a.keep l y,rfl⟩,⟨_,_,hx,a.keep l x,rfl⟩,
    ⟨_,_,hy,rfl,a.keep l y⟩⟩
  exact ⟨s.inc.injective.ne ne,fun e => hz ⟨_,e⟩,fun e => hz ⟨_,e⟩,
    c.val,c.property,⟨xc,yc⟩,zc⟩

theorem legal_exists {l m : ℕ} (hm : l ≤ m) {u v} (h : a.atRim l u v) :
    ∃ r, a.Legal m l u v r := by
  induction hm using Nat.decreasingInduction generalizing u v with
  | self => exact ⟨_,.finish h⟩
  | of_succ l _ ih =>
    obtain ⟨z,e,h₁,h₂⟩ := a.can_choose h
    obtain ⟨r,hr⟩ := ih h₁
    obtain ⟨s,hs⟩ := ih h₂
    exact ⟨_,.fork h e hr hs⟩

variable {a}
theorem atRim.tile (mark : a.Marked t) {m : ℕ} {u v} (h : a.atRim (m+1) u v) :
    ∃ j ∉ a.oldTiles t m, ∃ i k, i ≠ k ∧ (t j).label i = u ∧ (t j).label k = v := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  obtain ⟨z,hz⟩ := h
  obtain ⟨c,hc,⟨hx,hy⟩,_⟩ := hz.1.2.2.2
  obtain ⟨j,hj⟩ := mark _ ⟨c,hc⟩
  obtain ⟨i,hi⟩ := hj _ hx
  obtain ⟨k,hk⟩ := hj _ hy
  exact ⟨j,a.late ⟨_,hz⟩ j hi hk,i,k,fun e =>
    hz.1.1 ((a.code _).injective (hi.symm.trans ((congrArg _ e).trans hk))),hi,hk⟩

theorem bend.face (mark : a.Marked t) {l} {u v z} (h : a.bend l u v z)
    (ha : A ∈ a.level 0) (hb : B ∈ a.level 0)
    (hu : Off A B u) (hv : Off A B v) : FaceAt t A B u z v := by
  obtain ⟨hz,x,y,q,he,rfl,rfl,rfl⟩ := h
  obtain ⟨c,hc,⟨hx,hy⟩,hq⟩ := he.2.2.2
  obtain ⟨j,hj⟩ := mark _ ⟨c,hc⟩
  have off : Off A B (a.code (l+1) q) :=
    ⟨fun h => (mem_sdiff.mp hz).2 (h.symm ▸ a.mono (Nat.zero_le l) ha),
     fun h => (mem_sdiff.mp hz).2 (h.symm ▸ a.mono (Nat.zero_le l) hb)⟩
  exact ⟨hu,off,hv,j,hj _ hx,hj _ hq,hj _ hy⟩

inductive Draw (p : Poles n A B) (O : Set H) (o : H) :
    Plan V → V → V → ∀ {x y : ℂ}, Path x y → Prop
  | finish {c d x u v y} {l : Path x u} {m : Path u v} {r : Path v y} {e : I → H}
      (he : p.Trim O c d e) (hl : ∀ i, 0 < (l i / p.z c).re)
      (hm : ∀ i, m i = p.view o (e i))
      (hr : ∀ i, 0 < (r i / p.z d).re) :
      Draw p O o .finish c d ((l.trans m).trans r)
  | fork {c z d x u y r s} {γ : Path x u} {η : Path u y}
      (h : Draw p O o r c z γ) (k : Draw p O o s z d η) :
      Draw p O o (.fork z r s) c d (γ.trans η)

end Address
end CFMPA.Quant.Physical.Tower
