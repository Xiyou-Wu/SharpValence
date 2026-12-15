import Lean_Code.Proofs.Local.WallIso
import Lean_Code.Proofs.Descent.Connected

/-! Any covering projection admits a unique pointed lift on a whole
closed truncated simplex, including the lateral faces. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Topology
open CFMPA.Descent.PathMetric
open scoped unitInterval

theorem pc_piece (G : Realization.Gram) : PreconnectedSpace (Piece G) :=
  Subtype.preconnectedSpace (block_convex G).isPreconnected

instance faceTopology (G : Realization.Gram) (i : Idx) : TopologicalSpace (Face G i) :=
  inferInstanceAs (TopologicalSpace {x : Vec // Block G x ∧ x i = 0})

theorem pc_face (G : Realization.Gram) (i : Idx) : PreconnectedSpace (Face G i) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  suffices Convex ℝ {x : Vec | Block G x ∧ x i = 0} from this.isPreconnected
  intro x hx y hy a b ha hb he
  refine ⟨block_convex G hx.1 hy.1 ha hb he,?_⟩
  simp [hx.2,hy.2]

variable {W T : Type} {n : W → V4} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {π : wallRegion n → Glued c}

theorem lift_piece (hp : IsCoveringMap π) (t : T) (x : Piece (A t)) (y : wallRegion n)
    (hy : π y = point c t x) :
    ∃ f : Piece (A t) → wallRegion n, Continuous f ∧ (∀ z, π (f z) = point c t z) ∧ f x = y := by
  let R (q : I × Piece (A t)) : Piece (A t) :=
    ⟨(1-q.1.val) • x.val + q.1.val • q.2.val,
     block_convex _ x.property q.2.property (sub_nonneg.mpr q.1.property.2)
       q.1.property.1 (sub_add_cancel _ _)⟩
  have hc : Continuous R :=
    ((continuous_const.sub continuous_fst.subtype_val).smul continuous_const |>.add
      (continuous_fst.subtype_val.smul continuous_snd.subtype_val)).subtype_mk _
  have pc : Continuous (point c t) := continuous_quot_mk.comp continuous_sigmaMk
  let G : C(I × Piece (A t),Glued c) := ⟨point c t ∘ R,pc.comp hc⟩
  let a := ContinuousMap.const (Piece (A t)) y
  have H (z) : G (0,z) = π (a z) :=
    (congrArg (point c t) (show R (0,z) = x from Subtype.ext (by simp [R]))).trans hy.symm
  let g := hp.liftHomotopy G a H
  have proj (u z) : π (g (u,z)) = point c t (R (u,z)) :=
    congrFun (hp.liftHomotopy_lifts G a H) (u,z)
  refine ⟨fun z => g (1,z),g.continuous.comp (continuous_const.prodMk continuous_id),
    fun z => (proj 1 z).trans (congrArg (point c t) (Subtype.ext (by simp [R]))),?_⟩
  have eq (u : I) : R (u,x) = x := Subtype.ext (Convex.combo_self (sub_add_cancel _ _) _)
  exact congrFun (hp.eq_of_comp_eq (g₁ := fun u => g (u,x)) (g₂ := fun _ => y)
    (g.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    (funext fun u => (proj u x).trans ((congrArg (point c t) (eq u)).trans hy.symm))
    0 (hp.liftHomotopy_zero G a H _)) 1

theorem lift_piece_unique (hp : IsCoveringMap π) (t : T) (x : Piece (A t))
    {f g : Piece (A t) → wallRegion n}
    (cf : Continuous f) (cg : Continuous g) (pf : ∀ z, π (f z) = point c t z)
    (pg : ∀ z, π (g z) = point c t z) (eq : f x = g x) : f = g := by
  letI := pc_piece (A t)
  exact hp.eq_of_comp_eq cf cg (funext fun z => (pf z).trans (pg z).symm) x eq
end CFMPA.Kojima
#print axioms CFMPA.Kojima.lift_piece
#print axioms CFMPA.Kojima.lift_piece_unique
