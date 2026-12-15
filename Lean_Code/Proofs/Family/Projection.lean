import Lean_Code.Proofs.Family.Radial
import Lean_Code.Proofs.Family.Vertex

/-! R2 §12. Actual projection onto the glued word, for any metric
agreeing locally with the marked hyperbolic pieces. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMPA.Descent CFMPA.Kojima

theorem Lift.model {T : Type} [Fintype T] {P : Pairing T} {Q : Flags.Pairing T}
    (r : Relabel P (Glue.pairing Q)) {b : T} (h : Function.Surjective (Actual.base (Q := Q) (b := b)))
    {L : Edge P → ℝ} (can : Canonical P L)
    (hp : ∀ e, 1 < Real.cosh (L e))
    (d : MetricSpace (Glued (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp)))
    (hd : LocalPieces (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp) d) :
    Nonempty (Model (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp) d) := by
  obtain ⟨j,_⟩ := h b
  obtain ⟨n,t,hn,sp,_,reads,ha,sep,_,de,φ,hφ,_⟩ := can.2 r b ⟨j⟩
  let c := gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp
  have he (k) : (t k).A = gramOf (edgeMap P) (Real.cosh ∘ L) hp (Actual.base k) :=
    slots_inj (funext fun i => (reads _ _).trans (slots_base P hp _ _).symm)
  obtain ⟨p,hc,ho,hm⟩ := Lift.cover r h c (Development.compatible sp) he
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
  exact ⟨⟨_,_,n,hn,t,Actual.base,he,ha,sep,de,q, ⟨hc.comp_homeomorph φ.symm,
    ho.comp φ.symm.surjective,Lift.radial hn t c d hd de Actual.base he q hq,hq⟩⟩⟩

theorem word_model {m : ℕ} [NeZero m] (w : Word m) (hm : 2 ≤ m)
    {L : Edge (pairing w) → ℝ} (g : Geometry (pairing w) L)
    (h : ∀ e, 1 < Real.cosh (L e))
    (d : MetricSpace (Glued (gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) h)))
    (hd : LocalPieces (gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) h) d) :
    Nonempty (Model (gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) h) d) := by
  let r : Relabel (pairing w) (Glue.pairing (flags w)) := ⟨fun _ => Equiv.refl _,fun _ _ =>
    ⟨rfl,fun _ => rfl⟩⟩
  let b := Gallery.anchor (flags w) (0,0)
  apply Lift.model (b := b) r _ (Kojima.word w hm g) h d hd
  intro t
  obtain ⟨u,hu⟩ := Component.onto (flags w) t
  refine ⟨⟨u,?_⟩,hu⟩
  rw [idx,hu]
  exact dual_connected w (Gallery.anchor (flags w)) (fun s i =>
    (Gallery.across (flags w) s i).symm) t (0,0)

end CFMPA.Family
#print axioms CFMPA.Family.word_model
