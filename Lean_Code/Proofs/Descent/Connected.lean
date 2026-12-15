import Lean_Code.Proofs.Descent.Intrinsic
import Lean_Code.Proofs.Volume.Global

/-! Connectedness of the topological gluing agrees with connectedness of
the face graph, even with repeated edges and without orientability. -/
noncomputable section
namespace CFMPA.Descent.PathMetric
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Volume
open Relation

theorem block_convex (A : Realization.Gram) : Convex ℝ { x | Block A x } := by
  intro x hx y hy a b ha hb hab
  change Block A x at hx
  change Block A y at hy
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.nonneg i)) (mul_nonneg hb (hy.nonneg i)),?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hx.total,hy.total,mul_one,hab]
  · intro i
    have e : row A (a • x + b • y) i = a * row A x i + b * row A y i := by
      simp only [row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
        Finset.sum_add_distrib,Finset.mul_sum]
    rw [e]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.cut i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy.cut i))

theorem face_nonempty (A : Realization.Gram) (i : Idx) : Nonempty (Face A i) := by
  have two : ∀ i : Fin 4, ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨j,k,hj,hk,ne⟩ := two i
  exact ⟨corner A j k,(corner_mem A ne).1,by simp [corner,scale,ray,hj,hk]⟩

def sample (A : Realization.Gram) : Piece A :=
  ⟨corner A 0 1,(corner_mem A (by decide : (0 : Idx) ≠ 1)).1⟩

variable {T : Type} {P : Pairing T} {A : T → Realization.Gram} (p : Compatible P A)

theorem preconnected_of_face (h : FaceConnected P) : PreconnectedSpace (Glued p) := by
  apply preconnectedSpace_of_forall_constant
  intro f hf x y
  have same (t : T) (u v : Piece (A t)) : f (point p t u) = f (point p t v) := by
    have pc : PreconnectedSpace (Piece (A t)) :=
      Subtype.preconnectedSpace (block_convex _).isPreconnected
    exact pc.constant (hf.comp (show Continuous (point p t) from
      continuous_quot_mk.comp continuous_sigmaMk))
  let a (t) := f (point p t (sample (A t)))
  have step (t : T) (i : Idx) : a t = a (P.mate t i) := by
    obtain ⟨z⟩ := face_nonempty (A t) i
    exact (same _ _ ⟨z.val,z.property.1⟩).trans
      ((congrArg f (glued_pair p t i z)).trans (same _ _ _))
  have eq (t u : T) : a t = a u := by
    induction h t u with
    | refl => rfl
    | tail _ hz ih =>
      obtain ⟨i,rfl⟩ := hz
      exact ih.trans (step _ i)
  obtain ⟨⟨t,z⟩,rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨u,w⟩,rfl⟩ := Quot.exists_rep y
  exact (same t z _).trans ((eq t u).trans (same u _ w))

theorem face_of_preconnected (h : PreconnectedSpace (Glued p)) : FaceConnected P := by
  classical
  intro t u
  let R (v : T) := ReflTransGen (fun v w => ∃ i, P.mate v i = w) t v
  let c (x : Pieces A) := decide (R x.1)
  have hc : Continuous c := continuous_sigma_iff.mpr fun t => by
    change Continuous (fun _ : Piece (A t) => decide (R t))
    exact continuous_const
  have seam : ∀ x y, Seam p x y → c x = c y := by
    rintro _ _ ⟨v,i,x⟩
    have hw : R v ↔ R (P.mate v i) := ⟨fun hv => ReflTransGen.tail hv ⟨i,rfl⟩,
      fun hv => ReflTransGen.tail hv ⟨P.label v i i,P.reverse v i⟩⟩
    exact decide_eq_decide.mpr hw
  have k := h.constant (continuous_quot_lift seam hc)
    (x := point p t (sample _)) (y := point p u (sample _))
  exact (decide_eq_decide.mp k).mp ReflTransGen.refl

theorem preconnected_iff : PreconnectedSpace (Glued p) ↔ FaceConnected P :=
  ⟨face_of_preconnected p,preconnected_of_face p⟩

theorem core_preconnected_iff (R : Pairing T) :
    PreconnectedSpace (Kernel.FixedCore R) ↔ FaceConnected R :=
  preconnected_iff (Kernel.standard_compatible R)

theorem intrinsic_of_faces [Fintype T] [Nonempty T] (R : Pairing T)
    (conn : FaceConnected R) (h : Review.NoReturn R) (d : Seven R) :
    ∃ L, Geometry R L ∧ (∀ K, Equations R K → K = L) ∧
      ∃ s : Closed R (Real.cosh ∘ L),
        IntrinsicAtlas (gramOf_compatible (edgeMap R) _ s.pos) := by
  haveI := (core_preconnected_iff R).mpr conn
  exact main_intrinsic R h d

end CFMPA.Descent.PathMetric
