import Lean_Code.Proofs.Cover.WallLift

/-! The two systems of block maps share their deck transitions. Hence
normalized chords project to a continuous homotopy on the quotient.
Currying in the compact-open topology avoids any product quotient
assumptions on the spaces involved. -/
noncomputable section
namespace CFMPA.Family.Weak.Model
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
open scoped Classical
variable {T U : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)} (M : CFMPA.Family.Weak.Model c d)
open CFMPA.Descent.Marking Kernel
open scoped unitInterval
variable (Q : Pairing U) (e : FixedCore Q ≃ₜ Glued c)
  (hb : ∀ z, e z ∈ Spec.boundary c ↔ z ∈ Spec.boundary (standard_compatible Q))
  (F G : U → Piece standard → wallRegion M.n) (L : U → Idx → M.I)
  (hF : ∀ u, Continuous (F u))
  (hp : ∀ u x, M.π (F u x) = e (point (standard_compatible Q) u x))
  (hL : ∀ u i (x : Piece standard), row standard x.val i = 0 →
    lorentz (F u x).val.val (M.n (L u i)) = 0)
  (hd : ∀ u i, ∃ d : V4 ≃ₗ[ℝ] V4, (∀ a b, lorentz (d a) (d b) = lorentz a b) ∧
    (∀ x : Face standard i, d (F u (onFace x)).val.val =
      (F (Q.mate u i) (onFace (((standard_compatible Q) u i).faceEquiv x))).val.val) ∧
    (∀ x : Face standard i, d (G u (onFace x)).val.val =
      (G (Q.mate u i) (onFace (((standard_compatible Q) u i).faceEquiv x))).val.val) ∧
    (∀ p q : wallRegion M.n, d p.val.val = q.val.val → M.π p = M.π q))
  (hG : ∀ u, Continuous (G u))
  (hGwall : ∀ u i (x : Piece standard), row standard x.val i = 0 →
    lorentz (G u x).val.val (M.n (L u i)) = 0)

include hF hd hG in
theorem wall_path :
    ∃ k : C(FixedCore Q,C(I,Glued c)), ∀ u x t, k (point (standard_compatible Q) u x) t =
      M.π (wallArc t (F u x) (G u x)) := by
  let a (u : U) : C(Piece standard × I,Glued c) :=
    ⟨fun p => M.π (wallArc p.2 (F u p.1) (G u p.1)),M.proj.cover.continuous.comp
      (continuous_wallArc continuous_snd ((hF u).comp continuous_fst) ((hG u).comp continuous_fst))⟩
  let g : Pieces (fun _ : U => standard) → C(I,Glued c) := fun p => (a p.1).curry p.2
  have hc : Continuous g := continuous_sigma_iff.mpr (fun u => (a u).curry.continuous)
  have he (p q) (h : Seam (standard_compatible Q) p q) : g p = g q := by
    cases h with
    | face u i w =>
      obtain ⟨d,hd,hf,hg,hq⟩ := hd u i
      ext t
      apply hq
      exact arc_eq t d.toLinearMap (fun v => hd v v) (hf w) (hg w)
  let k : FixedCore Q → C(I,Glued c) := Quot.lift g he
  have hk : Continuous k := isQuotientMap_quot_mk.continuous_iff.mpr hc
  exact ⟨⟨k,hk⟩,fun _ _ _ => rfl⟩

include hF hp hd hG in
theorem wall_tracks :
    ∃ f : wallRegion M.n → wallRegion M.n, Continuous f ∧
      ∀ p : wallRegion M.n, ∃ u y, ∃ g : wallRegion M.n ≃ₜ wallRegion M.n,
        p = g (F u y) ∧ f p = g (G u y) ∧ ∀ x, M.π (g x) = M.π x := by
  obtain ⟨k,hk⟩ := M.wall_path Q F G hF hd hG
  let H : C(I × wallRegion M.n,Glued c) :=
    ⟨fun z => k (e.symm (M.π z.2)) z.1,
      (k.continuous.comp (e.symm.continuous.comp (M.proj.cover.continuous.comp
        continuous_snd))).eval continuous_fst⟩
  have rep (p : wallRegion M.n) : ∃ u y, M.π (F u y) = M.π p := by
    obtain ⟨⟨u,y⟩,he⟩ := Quot.exists_rep (e.symm (M.π p))
    exact ⟨u,y,(hp u y).trans ((congrArg e he).trans (e.apply_symm_apply _))⟩
  have track {u y p} (h : M.π (F u y) = M.π p) (t : I) :
      H (t,p) = M.π (wallArc t (F u y) (G u y)) := by
    change k (e.symm (M.π p)) t = _
    rw [← h,hp,e.symm_apply_apply,hk]
  have zero (u y) : wallArc 0 (F u y) (G u y) = F u y := Subtype.ext (arc_zero _ _)
  have init (p) : H (0,p) = M.π ((ContinuousMap.id _) p) := by
    obtain ⟨u,y,h⟩ := rep p
    rw [track h,zero]
    exact h
  let lift := M.proj.cover.liftHomotopy H (ContinuousMap.id _) init
  refine ⟨fun p => lift (1,p),lift.continuous.comp (continuous_const.prodMk continuous_id),
    fun p => ?_⟩
  obtain ⟨u,y,h⟩ := rep p
  obtain ⟨g,hg,hg'⟩ := M.deck_homeo _ _ h
  refine ⟨u,y,g,hg.symm,?_,hg'⟩
  have h₁ (t : I) : M.π (lift (t,p)) = H (t,p) :=
    congrFun (M.proj.cover.liftHomotopy_lifts H (ContinuousMap.id _) init) (t,p)
  have h₂ : lift (0,p) = g (wallArc 0 (F u y) (G u y)) := by
    rw [zero,hg];exact M.proj.cover.liftHomotopy_zero H _ init p
  have h₃ : (fun t => lift (t,p)) = (fun t => g (wallArc t (F u y) (G u y))) :=
    M.proj.cover.eq_of_comp_eq (lift.continuous.comp (continuous_id.prodMk continuous_const))
      (g.continuous.comp (continuous_wallArc continuous_id continuous_const continuous_const))
      (funext fun t => (h₁ t).trans ((track h t).trans (hg' _).symm)) 0 h₂
  exact (congrFun h₃ 1).trans (congrArg g (Subtype.ext (arc_one _ _)))

end CFMPA.Family.Weak.Model
