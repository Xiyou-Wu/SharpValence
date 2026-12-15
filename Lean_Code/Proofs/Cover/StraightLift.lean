import Lean_Code.Proofs.Cover.WallPath

/-! The lifted endpoint carries each wall into itself. Its displacement
is bounded uniformly by finitely many compact model blocks, since each
track is the translate of the corresponding block track. -/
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

include hF hG in
theorem finite_displacement [Fintype U] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u y, -lorentz (vec (F u y)) (vec (G u y)) ≤ C := by
  have hc (u) : Continuous (fun y => -lorentz (vec (F u y)) (vec (G u y))) := by
    have H := (hF u).subtype_val.subtype_val
    have H' := (hG u).subtype_val.subtype_val
    have H₀ (i : Idx) := (continuous_apply i).comp H
    have H₁ (i : Idx) := (continuous_apply i).comp H
    have H₂ (i : Idx) := (continuous_apply i).comp H'
    exact (((((H₀ 0).mul (H₂ 0)).neg.add ((H₁ 1).mul (H₂ 1))).add
      ((H₁ 2).mul (H₂ 2))).add ((H₁ 3).mul (H₂ 3))).neg
  choose B hB using fun u => isCompact_univ.exists_bound_of_continuousOn (hc u).continuousOn
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  exact ⟨max C 1,le_max_right _ _,fun u y =>
    (le_abs_self _).trans ((hB u y (mem_univ _)).trans
      ((hC (mem_range_self u)).trans (le_max_left _ _)))⟩

include hb hF hp hL hd hG hGwall in
theorem straight_lift [Fintype U] :
    ∃ f : wallRegion M.n → wallRegion M.n, Continuous f ∧
      (∀ x i, lorentz x.val.val (M.n i) = 0 → lorentz (f x).val.val (M.n i) = 0) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ x, -lorentz x.val.val (f x).val.val ≤ C) ∧
      ∀ x, ∃ u y, M.π (f x) = M.π (G u y) := by
  obtain ⟨f,hc,h⟩ := M.wall_tracks Q e F G hF hp hd hG
  refine ⟨f,hc,?_,?_,?_⟩
  · intro x i hi
    obtain ⟨u,y,g,hx,hf,hg⟩ := h x
    have hp' : M.π x ∈ Spec.boundary c := (M.projection_boundary _).mpr ⟨i,hi⟩
    rw [hx,hg,hp,hb,point_boundary] at hp'
    obtain ⟨j,hj⟩ := hp'
    obtain ⟨d,hform,hdg,hwall⟩ := M.deck_extension g hg x
    obtain ⟨k,hk⟩ := hwall (L u j)
    have h₀ : lorentz (vec x) (M.n k) = 0 := by
      rw [hx,hk,← hdg,hform]
      exact hL _ _ _ hj
    have he : i = k := by_contra fun ne => (M.hn.strict ne hi).ne h₀
    change lorentz (vec (f x)) _ = 0
    rw [he,hf,hk,← hdg,hform]
    exact hGwall _ _ _ hj
  · obtain ⟨C,hC,hb'⟩ := M.finite_displacement F G hF hG
    refine ⟨C,hC,fun x => ?_⟩
    obtain ⟨u,y,g,hx,hf,hg⟩ := h x
    obtain ⟨d,hform,hdg,_⟩ := M.deck_extension g hg x
    change -lorentz (vec x) (vec (f x)) ≤ _
    rw [hf,hx,← hdg,← hdg,hform]
    exact hb' _ _
  intro x
  obtain ⟨u,y,g,_,hf,hg⟩ := h x
  exact ⟨u,y,(congrArg M.π hf).trans (hg _)⟩

end CFMPA.Family.Weak.Model
