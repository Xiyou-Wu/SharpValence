import Lean_Code.Proofs.Cover.RawMark

/-! R2 §4. The path projected here is the original marked edge in
each leaf of the given tree. No straightness is required. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMPA.Cover.Truncated CFMP7 CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open CFMPA.Quant.Axis Set Function Topology Filter
open scoped unitInterval Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} (w : Tower Q)


open CFMP7.Winding
variable {w} {n : V → V4} {J : Type} {t : J → Tile n} {q : w.names ≃ V}
    {e : w.body ≃ₜ wallRegion n} {B : ℝ} {a b u v : V} {m l : ℕ}

inductive RawDraw (w : Tower Q) (q : w.names ≃ V) (e : w.body ≃ₜ wallRegion n)
    (p : Poles n a b) (hn : WallNormals n) (o : H) :
    Plan V → V → V → ∀ {x y : ℂ}, Path x y → Prop
  | finish {c d x u v y} {l : Path x u} {m : Path u v} {r : Path v y} {f : I → w.body}
      (he : w.Raw q c d f) (hl : ∀ i, 0 < (l i / p.z c).re)
      (hm : ∀ i, m i = p.view o (align e p hn (f i)))
      (hr : ∀ i, 0 < (r i / p.z d).re) :
      RawDraw w q e p hn o .finish c d ((l.trans m).trans r)
  | fork {c z d x u y r s} {γ : Path x u} {η : Path u y}
      (h : RawDraw w q e p hn o r c z γ) (k : RawDraw w q e p hn o s z d η) :
      RawDraw w q e p hn o (.fork z r s) c d (γ.trans η)

variable (M : w.Mounted q e t B) (p : Poles n a b) (hn : WallNormals n) {o : H}
    (ho : p.Inside o) (ha : a ∈ (w.labeling q).level 0) (hb : b ∈ (w.labeling q).level 0)
    {r : Plan V}

include M ha hb in
theorem RawDraw.viewed {x y : ℂ} {γ : Path x y} (h : w.RawDraw q e p hn o r u v γ)
    (legal : (w.labeling q).Legal (m+1) l u v r) (hu : Off a b u) (hv : Off a b v) :
    p.BentViewed t ((w.labeling q).oldTiles t m) B o u v γ := by
  induction h generalizing l with
  | finish he hl hm hr =>
    cases legal with
    | finish ray =>
      obtain ⟨j,_,i,k,_,rfl,rfl⟩ := ray.tile M.mark
      exact Poles.BentViewed.start ⟨hu,hv,hv,j,⟨i,rfl⟩,⟨k,rfl⟩,⟨k,rfl⟩⟩
        (bent M p hn ray he) hl hm hr
  | fork _ _ ih ih' =>
    cases legal with
    | fork _ e h k =>
      have face := e.face M.mark ha hb hu hv
      exact .split face (ih h hu face.2.1) (ih' k face.2.1 hv)

include M ha hb ho in
theorem raw_draw
    (clear : ∀ u v, (w.labeling q).atRim (m+1) u v → ∀ z ∈ w.edgeSet q u v,
      rayOf (Poles.endVec o (align e p hn z)) ≠ 0)
    (legal : (w.labeling q).Legal (m+1) l u v r) (hu : Off a b u) (hv : Off a b v) :
    ∃ γ : Path (p.z u) (p.z v), w.RawDraw q e p hn o r u v γ := by
  induction legal with
  | @finish u v h =>
    obtain ⟨f,hf⟩ := raw_exists h
    let j := align e p hn ∘ f
    have hc : Continuous j :=
      (p.alignment hn).continuous.comp (e.continuous.comp hf.cont).subtype_val
    have hm : Continuous (p.view o ∘ j) := p.view_cont continuous_const hc
      (fun i => clear u v h _ (hf.runs i))
    let edge : Path (p.view o (j 0)) (p.view o (j 1)) := ⟨⟨_,hm⟩,rfl,rfl⟩
    refine ⟨_,RawDraw.finish (m := edge) (l := Axis.chord _ _) (r := (Axis.chord _ _).symm)
      hf (Poles.chord_re (p.wall_re hn hu ho (align_wall M p hn _ hf.first))) (fun _ => rfl) ?_⟩
    exact fun s => Poles.chord_re (p.wall_re hn hv ho (align_wall M p hn _ hf.last)) (unitInterval.symm s)
  | fork _ e _ _ left right =>
    have face := e.face M.mark ha hb hu hv
    obtain ⟨γ,h⟩ := left hu face.2.1
    obtain ⟨η,k⟩ := right face.2.1 hv
    exact ⟨_,.fork h k⟩

end CFMPA.Quant.Physical.Tower

