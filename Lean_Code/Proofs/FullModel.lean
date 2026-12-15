import Lean_Code.Proofs.Family.WeakBuild
import Lean_Code.Proofs.TwoSheets
import Lean_Code.Interfaces.Free

/-! The development of a nonorientable gluing, composed with its finite
orientation cover. The chart criterion is applied directly to the composite. -/
noncomputable section
namespace CFMPA.Family.Weak
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel CFMP7.Descent.Rigidity
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMPA.Descent CFMPA.Volume CFMPA.Cover.Charts CFMPA.Review.Branch

variable {T : Type} [Fintype T] (P : Pairing T)

def eraseSystem (o : Review.NoReturn P) {J E : Type} [TopologicalSpace E]
    (S : System (Cover.Q P) J E) : System P J E where
  label j := (S.label j).1
  chart := S.chart
  surj := S.surj
  open_iff := S.open_iff
  transfer := S.transfer
  compatible j k x y h := congrArg (erase P) (S.compatible j k x y h)
  mate j i := by
    obtain ⟨k,h,e⟩ := S.mate j i
    exact ⟨k,congrArg Prod.fst h,e⟩
  unique j k x e h y := by
    apply S.unique j k x _ h
    have H := S.compatible j k x x h
    revert H e
    generalize S.label j = u
    generalize S.label k = v
    obtain ⟨a,p⟩ := u
    obtain ⟨b,q⟩ := v
    intro e H
    change a = b at e
    subst b
    by_cases z : q = p
    · rw [z]
    rw [Int.units_ne_iff_eq_neg.mp z] at H
    exact (turn_free P o (base (Cover.Q P) (a,p) x) H.symm).elim

theorem eraseCover (o : Review.NoReturn P) {Q : Flags.Pairing (T × ℤˣ)} (r : Relabel (Cover.Q P) (Glue.pairing Q)) {b : T × ℤˣ}
    (h : Function.Surjective (Actual.base (Q := Q) (b := b)))
    {A : T → Realization.Gram} (c : Compatible P A)
    {B : Members Q b → Realization.Gram} (d : Compatible (Actual.lifted r b) B)
    (he : ∀ j, B j = A (Actual.base j).1) :
    ∃ p : Glued d → Glued c, IsCoveringMap p ∧ Function.Surjective p ∧
      ∀ j (x : Piece (B j)) (y : Piece (A (Actual.base j).1)), x.val = y.val →
        p (point d j x) = point c (Actual.base j).1 y := by
  let S := eraseSystem P o (Lift.system r b)
  have onto : Function.Surjective S.label := fun t => by
    obtain ⟨j,hj⟩ := h (t,1)
    exact ⟨j,congrArg Prod.fst hj⟩
  let f := fixedCoreHomeomorph d
  let g := fixedCoreHomeomorph c
  refine ⟨g.symm ∘ S.p ∘ f, ((S.covering onto).comp_homeomorph f).homeomorph_comp g.symm,
    g.symm.surjective.comp ((S.onto onto).comp f.surjective),?_⟩
  intro j x y e
  apply g.injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  change S.p (S.chart j (blockHomeomorph (B j) standard x)) =
    base P (Actual.base j).1 (blockHomeomorph (A (Actual.base j).1) standard y)
  rw [S.project]
  apply congrArg (base P (Actual.base j).1)
  apply Subtype.ext
  change changeBlock (B j) standard x.val = changeBlock (A (Actual.base j).1) standard y.val
  rw [e,he]

variable [Nonempty T]

theorem full_model (conn : FaceConnected P) (o : Review.NoReturn P) (sev : Seven P)
    {L : Edge P → ℝ} (g : Geometry P L) (hp : ∀ e, 1 < (Real.cosh ∘ L) e)
    (d : MetricSpace (Glued (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp)))
    (hd : LocalPieces (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp) d) :
    Nonempty (Model (gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp) d) := by
  by_cases ho : Orientable P
  · exact model P conn ho sev g hp d hd
  have cc := Complexity.connected_lift P conn ho
  have gg := Complexity.geometry_double P o sev g
  obtain ⟨Q,σ,he⟩ := Cover.orientable P
  let r : Relabel (Cover.Q P) (Glue.pairing Q) := ⟨σ,he⟩
  let t₀ := Classical.arbitrary (T × ℤˣ)
  let b := Gallery.anchor Q t₀
  have h := base_onto _ cc r t₀
  obtain ⟨j,_⟩ := h b
  obtain ⟨K,hK,dev⟩ := Actual.actual_finite r (Cover.seven P sev)
  have eq := rigidity _ gg (geometry_equations _ hK)
  subst K
  obtain ⟨n,t,hn,sp,_,reads,ha,sep,_,lf,φ,hφ,_⟩ := dev b ⟨j⟩
  let c := gramOf_compatible (edgeMap P) (Real.cosh ∘ L) hp
  have he' (k) : (t k).A = gramOf (edgeMap P) (Real.cosh ∘ L) hp (Actual.base k).1 :=
    Kojima.slots_inj (funext fun i => (reads _ _).trans (Kojima.slots_base P hp _ _).symm)
  obtain ⟨p,hc,ho,hm⟩ := eraseCover P o r h c (Development.compatible sp) he'
  let q := p ∘ φ.symm
  have hq : ∀ k (u : Piece (t k).A) (v : Piece
      (gramOf (edgeMap P) (Real.cosh ∘ L) hp (Actual.base k).1)),
      u.val = v.val → q (Lift.here hn t k u) = point c (Actual.base k).1 v := by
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
  exact ⟨⟨_,_,n,hn,t,(fun k => (Actual.base k).1),he',ha,sep,cov,lf,q,⟨hc.comp_homeomorph φ.symm,
    ho.comp φ.symm.surjective,radial hn t c d hd cov lf (fun k => (Actual.base k).1) he' q hq,hq⟩⟩⟩

end CFMPA.Family.Weak
