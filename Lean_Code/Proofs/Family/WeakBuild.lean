import Lean_Code.Proofs.Family.WeakRadial
import Lean_Code.Proofs.Descent.Connected

/-! Locally finite model for a connected orientable geometric gluing
of minimum degree seven. No positivity hypothesis on tilts. -/
noncomputable section
namespace CFMPA.Family.Weak
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMPA.Descent CFMPA.Volume

variable {T : Type} (P : Pairing T)

theorem base_onto (conn : FaceConnected P) {Q : Flags.Pairing T}
    (r : Relabel P (Glue.pairing Q)) (t₀ : T) :
    Function.Surjective (Actual.base (Q := Q) (b := Gallery.anchor Q t₀)) := by
  intro t
  obtain ⟨u,hu⟩ := Component.onto Q t
  refine ⟨⟨u,?_⟩,hu⟩
  rw [idx,hu]
  clear hu u
  induction conn t₀ t with
  | refl => rfl
  | tail h z ih =>
    obtain ⟨i,rfl⟩ := z
    rename_i s
    rw [← (r.same s i).1]
    exact (Gallery.across Q s (r.σ s i)).trans ih

variable [Fintype T] [Nonempty T]

theorem model (conn : FaceConnected P) (o : Orientable P) (sev : Seven P)
    {L : Edge P → ℝ} (g : Geometry P L) (hp : ∀ e, 1 < (Real.cosh ∘ L) e)
    (d : MetricSpace (Glued (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp)))
    (hd : LocalPieces (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp) d) :
    Nonempty (Model (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp) d) := by
  obtain ⟨Q,σ,he⟩ := o
  let r : Relabel P (Glue.pairing Q) := ⟨σ,he⟩
  let t₀ := Classical.arbitrary T
  let b := Gallery.anchor Q t₀
  have h := base_onto P conn r t₀
  obtain ⟨j,_⟩ := h b
  obtain ⟨K,hK,dev⟩ := Actual.actual_finite r sev
  have eq := rigidity P g (geometry_equations P hK)
  subst K
  obtain ⟨n,t,hn,sp,_,reads,ha,sep,_,lf,φ,hφ,_⟩ := dev b ⟨j⟩
  let c := gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp
  have he' (k) : (t k).A = gramOf (edgeMap P) (Real.cosh ∘ L) hp (Actual.base k) :=
    Kojima.slots_inj (funext fun i => (reads _ _).trans (Kojima.slots_base P hp _ _).symm)
  obtain ⟨p,hc,ho,hm⟩ := Lift.cover r h c (Development.compatible sp) he'
  let q := p ∘ φ.symm
  have hq : ∀ k (u : Piece (t k).A) (v : Piece
      (gramOf (edgeMap P) (Real.cosh ∘ L) hp (Actual.base k))),
      u.val = v.val → q (Lift.here hn t k u) = point c (Actual.base k) v := by
    intro k u v huv
    have e : Lift.here hn t k u = φ (point (Development.compatible sp) k u) :=
      Subtype.ext (hφ k u).symm
    unfold q
    rw [e,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact hm k u v huv
  have cov : ∀ x ∈ wallRegion n, ∃ k y, (t k).point hn y = x := by
    intro x hx
    obtain ⟨z,hz⟩ := φ.surjective ⟨x,hx⟩
    obtain ⟨⟨k,y⟩,rfl⟩ := Quot.exists_rep z
    exact ⟨k,y,(hφ k y).symm.trans (congrArg Subtype.val hz)⟩
  exact ⟨⟨_,_,n,hn,t,Actual.base,he',ha,sep,cov,lf,q,⟨hc.comp_homeomorph φ.symm,
    ho.comp φ.symm.surjective,radial hn t c d hd cov lf Actual.base he' q hq,hq⟩⟩⟩

theorem exists_model (conn : FaceConnected P) (o : Orientable P) (sev : Seven P)
    {L : Edge P → ℝ} (g : Geometry P L) (hp : ∀ e, 1 < (Real.cosh ∘ L) e) :
    ∃ d : MetricSpace (Glued (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp)),
      Nonempty (Model (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp) d) := by
  obtain ⟨_,_,d,_,hd,_⟩ := g.2
  exact ⟨d,model P conn o sev g hp d hd⟩

end CFMPA.Family.Weak
#print axioms CFMPA.Family.Weak.exists_model
