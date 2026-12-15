import Lean_Code.Proofs.Family.Weak
import Lean_Code.Proofs.Local.Transport
import Lean_Code.Foundations.Geometry.SeamFiber

/-! Any two points in the same fiber determine a deck homeomorphism.
Its extension to Minkowski space is linear, preserves the Lorentz form,
and sends each wall normal to another wall normal. -/
noncomputable section
namespace CFMPA.Family.Weak.Model
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
open scoped Classical
variable {T U : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)} (M : CFMPA.Family.Weak.Model c d)

theorem projection_boundary (x : wallRegion M.n) :
    M.π x ∈ Spec.boundary c ↔ ∃ i, lorentz (vec x) (M.n i) = 0 := by
  obtain ⟨j,u,hu⟩ := M.cover x.val x.property
  let v : Piece (A (M.base j)) := ⟨u.val,by rw [← M.eq];exact u.property⟩
  have he : x = ⟨_,(M.t j).mem M.hn u⟩ := Subtype.ext hu.symm
  rw [he,M.proj.marked j u v rfl,point_boundary]
  have hr (k) : row (A (M.base j)) v.val k = row (M.t j).A u.val k :=
    congrArg (fun B => row B u.val k) (M.eq j).symm
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,((M.t j).mem_plane M.hn u _).mpr ⟨k,rfl,(hr k).symm.trans hk⟩⟩
  rintro ⟨i,hi⟩
  obtain ⟨k,_,hk⟩ := ((M.t j).mem_plane M.hn u i).mp hi
  exact ⟨k,(hr k).trans hk⟩

theorem deck_homeo (p q : wallRegion M.n) (he : M.π p = M.π q) :
    ∃ g : wallRegion M.n ≃ₜ wallRegion M.n, g p = q ∧ ∀ x, M.π (g x) = M.π x := by
  have hp := M.proj.cover
  obtain ⟨g,cg,pg,eg⟩ := lift_map hp hp.continuous p q he
  obtain ⟨f,cf,pf,ef⟩ := lift_map hp hp.continuous q p he.symm
  letI := connected_wall p
  refine ⟨⟨⟨g,f,?_,?_⟩,cg,cf⟩,eg,pg⟩
  · exact congrFun (hp.eq_of_comp_eq (cf.comp cg) continuous_id
      (funext fun a => by simp [pf,pg]) p (by simp [eg,ef]))
  exact congrFun (hp.eq_of_comp_eq (cg.comp cf) continuous_id
    (funext fun a => by simp [pf,pg]) q (by simp [eg,ef]))

theorem deck_extension (g : wallRegion M.n ≃ₜ wallRegion M.n)
    (hg : ∀ x, M.π (g x) = M.π x) (p : wallRegion M.n) :
    ∃ L : V4 ≃ₗ[ℝ] V4, (∀ a b, lorentz (L a) (L b) = lorentz a b) ∧
      (∀ x, L (vec x) = vec (g x)) ∧ ∀ i, L (M.n i) ∈ range M.n := by
  obtain ⟨j,_⟩ := M.cover p.val p.property
  have h (x) : ∀ᶠ y in 𝓝 x, lorentz (vec (g x)) (vec (g y)) = lorentz (vec x) (vec y) := by
    filter_upwards [M.proj.radial x,
      (g.continuous.tendsto x).eventually (M.proj.radial (g x))] with y hy hy'
    rw [hg x,hg y] at hy'
    exact neg_inj.mp (hy'.symm.trans hy)
  obtain ⟨L,hL,hg'⟩ := radial_extension M.hn M.hn (M.t j) (M.t j)
    (M.ord j) (M.ord j) g h
  exact ⟨L,hL,hg',wall_map M.hn M.hn (M.t j) g L hL hg'⟩

theorem deck_at (p q : wallRegion M.n) (he : M.π p = M.π q) :
    ∃ d : V4 ≃ₗ[ℝ] V4, (∀ a b, lorentz (d a) (d b) = lorentz a b) ∧
      d p.val.val = q.val.val ∧ ∀ x : wallRegion M.n, ∃ y : wallRegion M.n,
        d x.val.val = y.val.val ∧ M.π x = M.π y := by
  obtain ⟨g,hg,h⟩ := M.deck_homeo p q he
  obtain ⟨L,hL,he',_⟩ := M.deck_extension g h p
  exact ⟨L,hL,(he' p).trans (congrArg vec hg),fun x => ⟨_,he' x,(h x).symm⟩⟩

end CFMPA.Family.Weak.Model

namespace CFMPA.Kojima.Model
open CFMP7 CFMP7.Realization
abbrev toWeak {T : Type} {P : Pairing T} {A : T → Realization.Gram}
    {c : Compatible P A} {d : MetricSpace (Glued c)} (M : CFMPA.Kojima.Model c d) :
    CFMPA.Family.Weak.Model c d :=
  ⟨M.I,M.J,M.n,M.hn,M.t,M.base,M.eq,M.ord,M.sep,M.decomp.cover,M.decomp.finite,M.π,M.proj⟩
end CFMPA.Kojima.Model
