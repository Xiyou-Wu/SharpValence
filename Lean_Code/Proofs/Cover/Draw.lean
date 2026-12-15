import Lean_Code.Proofs.Cover.AllDetours

/-! R2 turn:lift. Each prescribed detour can actually be projected.
Every projection of that plan is a valid Viewed path. -/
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

variable {a} (p : Poles n A B) {o : H} {O : Set H} {m l : ℕ} {u v : V} {r : Plan V}

theorem viewed (mark : a.Marked t) (ha : A ∈ a.level 0) (hb : B ∈ a.level 0)
    {x y : ℂ} {γ : Path x y} (h : Draw p O o r u v γ)
    (legal : a.Legal (m+1) l u v r) (hu : Off A B u) (hv : Off A B v) :
    p.Viewed t O o u v γ := by
  induction h generalizing l with
  | finish he hl hm hr =>
    cases legal with
    | finish ray =>
      obtain ⟨j,_,i,k,_,rfl,rfl⟩ := ray.tile mark
      exact Poles.Viewed.start ⟨hu,hv,hv,j,⟨i,rfl⟩,⟨k,rfl⟩,⟨k,rfl⟩⟩ he hl hm hr
  | fork _ _ ih ih' =>
    cases legal with
    | fork _ e h k =>
      have face := e.face mark ha hb hu hv
      exact .split face (ih h hu face.2.1) (ih' k face.2.1 hv)

theorem one_draw (hn : WallNormals n) (ho : p.Inside o)
    (clear : p.Clear (p.outer t hn (a.oldTiles t m)) o)
    (mark : a.Marked t) (ray : a.atRim (m+1) u v) (hu : Off A B u) (hv : Off A B v) :
    ∃ γ : Path (p.z u) (p.z v), Draw p (p.outer t hn (a.oldTiles t m)) o .finish u v γ := by
  obtain ⟨j,out,i,k,ne,rfl,rfl⟩ := ray.tile mark
  obtain ⟨e,he⟩ := p.trim_exists (t := t) hn out ne
  have hc : Continuous (p.view o ∘ e) := p.view_cont continuous_const he.cont
    (fun s => by simpa [Descent.Marking.arc_one] using (clear 1 (e s) (he.deep s) (he.chamber s)))
  let edge : Path (p.view o (e 0)) (p.view o (e 1)) := ⟨⟨_,hc⟩,rfl,rfl⟩
  refine ⟨_,Draw.finish (m := edge) (l := Axis.chord _ _) (r := (Axis.chord _ _).symm)
    he (Poles.chord_re (p.wall_re hn hu ho he.left)) (fun _ => rfl) ?_⟩
  exact fun s => Poles.chord_re (p.wall_re hn hv ho he.right) (unitInterval.symm s)

theorem draw_exists (hn : WallNormals n) (ho : p.Inside o)
    (clear : p.Clear (p.outer t hn (a.oldTiles t m)) o)
    (mark : a.Marked t) (ha : A ∈ a.level 0) (hb : B ∈ a.level 0)
    (legal : a.Legal (m+1) l u v r) (hu : Off A B u) (hv : Off A B v) :
    ∃ γ : Path (p.z u) (p.z v), Draw p (p.outer t hn (a.oldTiles t m)) o r u v γ := by
  induction legal with
  | finish ray => exact one_draw p hn ho clear mark ray hu hv
  | fork _ e _ _ left right =>
    have face := e.face mark ha hb hu hv
    obtain ⟨γ,h⟩ := left hu face.2.1
    obtain ⟨η,k⟩ := right face.2.1 hv
    exact ⟨_,.fork h k⟩

theorem eventual (g : Tiled t A B) (ho : p.Inside o) (mark : a.Marked t)
    (ha : A ∈ a.level 0) (hb : B ∈ a.level 0)
    (h : a.atRim 0 u v) (hu : Off A B u) (hv : Off A B v) :
    ∀ᶠ m in atTop, let O := p.outer t g.hn (a.oldTiles t m)
      (∃ r, a.Legal (m+1) 0 u v r) ∧
      ∀ r, a.Legal (m+1) 0 u v r →
      (∃ γ : Path (p.z u) (p.z v), Draw p O o r u v γ) ∧
      ∀ γ : Path (p.z u) (p.z v), Draw p O o r u v γ →
        (∀ i, γ i ≠ 0) ∧ variation γ = (p.z v / p.z u).arg ∧ |variation γ| < Real.pi := by
  filter_upwards [p.clear_outer g ho (a.oldTiles t) (a.seen (t := t))] with m clear
  refine ⟨a.legal_exists (Nat.zero_le _) h,fun r legal =>
    ⟨draw_exists p g.hn ho clear mark ha hb legal hu hv,fun γ hγ => ?_⟩⟩
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  obtain ⟨_,⟨_,_,_,c,hc,⟨hx,hy⟩,_⟩,_⟩ := h
  obtain ⟨j,hj⟩ := mark 0 ⟨c,hc⟩
  exact p.complete_viewed g ho clear ⟨hu,hv,hv,j,hj _ hx,hj _ hy,hj _ hy⟩
    (viewed p mark ha hb hγ legal hu hv)

end Address
end CFMPA.Quant.Physical.Tower
