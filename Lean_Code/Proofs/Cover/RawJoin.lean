import Lean_Code.Proofs.Cover.RawArc

/-! R2 §4. Glue the projected leaves at the chosen representatives,
adding a straight center completion only at the two external ends. -/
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


inductive Original (w : Tower Q) (q : w.names ≃ V) (e : w.body ≃ₜ wallRegion n)
    (p : Poles n a b) (hn : WallNormals n) (o : H) (m : ℕ) (R : V → w.body) :
    Plan V → ∀ (u v : V) (i j : Bool),
      Path (tip e p hn o R u i) (tip e p hn o R v j) → Prop
  | finish {u v i j} {f : I → w.body}
      (he : w.Raw q u v f) {l r}
      (hl : w.Stub q e p hn o m R u (f 0) i l)
      (γ : Path (observed e p hn o (f 0)) (observed e p hn o (f 1)))
      (hm : ∀ s, γ s = observed e p hn o (f s))
      (hr : w.Stub q e p hn o m R v (f 1) j r) :
      Original w q e p hn o m R .finish u v i j ((l.trans γ).trans r.symm)
  | fork {u z v i j r s γ η}
      (h : Original w q e p hn o m R r u z i false γ)
      (k : Original w q e p hn o m R s z v false j η) :
      Original w q e p hn o m R (.fork z r s) u v i j (γ.trans η)

variable (M : w.Mounted q e t B) (p : Poles n a b) (hn : WallNormals n) {o : H}
    (ho : p.Inside o) {R : V → w.body}
    (ha : a ∈ (w.labeling q).level 0) (hb : b ∈ (w.labeling q).level 0) {r : Plan V}

include M ha hb ho in
theorem Original.raw {i j γ} (h : w.Original q e p hn o m R r u v i j γ)
    (legal : (w.labeling q).Legal m l u v r) (hu : Off a b u) (hv : Off a b v) :
    w.RawDraw q e p hn o r u v γ := by
  induction h generalizing l with
  | finish he hl γ hm hr =>
    exact .finish he (hl.re M p hn ho hu) hm (fun s => hr.re M p hn ho hv (unitInterval.symm s))
  | fork _ _ ih ih' =>
    cases legal with
    | fork _ e h k =>
      have face := e.face M.mark ha hb hu hv
      exact .fork (ih h hu face.2.1) (ih' k face.2.1 hv)

include M ha hb ho in
theorem original_exists (hR : w.Reps q m R)
    (clear : ∀ u v, (w.labeling q).atRim m u v → ∀ z ∈ w.edgeSet q u v,
      rayOf (Poles.endVec o (align e p hn z)) ≠ 0)
    (legal : (w.labeling q).Legal m l u v r) (hu : Off a b u) (hv : Off a b v)
    (i j : Bool) : ∃ γ, w.Original q e p hn o m R r u v i j γ := by
  induction legal generalizing i j with
  | @finish u v h =>
    obtain ⟨f,hf⟩ := raw_exists h
    let j' := align e p hn ∘ f
    have hc : Continuous j' :=
      (p.alignment hn).continuous.comp (e.continuous.comp hf.cont).subtype_val
    have hm : Continuous (p.view o ∘ j') := p.view_cont continuous_const hc
      (fun i => clear u v h _ (hf.runs i))
    let edge : Path (p.view o (j' 0)) (p.view o (j' 1)) := ⟨⟨_,hm⟩,rfl,rfl⟩
    obtain ⟨hl,hr⟩ := hf.ends h
    obtain ⟨x,y,_,hx,hy⟩ := h
    obtain ⟨l,hl'⟩ := stub_exists M p hn ho hu
      (hR _ ((w.labeling q).mem.mpr ⟨x,hx⟩)) hl i
    obtain ⟨r,hr'⟩ := stub_exists M p hn ho hv
      (hR _ ((w.labeling q).mem.mpr ⟨y,hy⟩)) hr j
    exact ⟨_,.finish hf hl' edge (fun _ => rfl) hr'⟩
  | fork _ e _ _ left right =>
    have face := e.face M.mark ha hb hu hv
    obtain ⟨γ,h⟩ := left hu face.2.1 i false
    obtain ⟨η,k⟩ := right face.2.1 hv false j
    exact ⟨_,.fork h k⟩

end CFMPA.Quant.Physical.Tower

