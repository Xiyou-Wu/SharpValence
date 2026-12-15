import Lean_Code.Foundations.Geometry.FaceDescent

noncomputable section
namespace CFMP7.Frame
open Realization Hyperbolic Spec Metric
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}
  {t s : T} {i j : Idx} {h : Ordinary (G t)} {g : Ordinary (G s)}
  {F L : Vec ≃ₗ[ℝ] V4} {r : ℝ} {x : Body (G t) h} {y : Body (G s) g}
  {c : Compatible P G}

theorem face_cross (K : Joins c y j x i L F r)
    (X : Slice x i F r) (Y : Slice y j L r)
    (opp : ∀ z, 0 ≤ F.symm z i ↔ L.symm z j ≤ 0)
    {u v} (hu : u ∈ ball x r) (hv : v ∈ ball y r) (e : place F u = place L v) :
    point c t u.pt = point c s v.pt := by
  have H := (opp _).mp (X.onto.1 hu).2
  rw [e] at H
  have he : L.symm (place L v) j = 0 := le_antisymm H (Y.onto.1 hv).2
  rw [place, LinearEquiv.symm_apply_apply,Realization.normalize] at he
  have hz : v.pt.val j = 0 := (mul_eq_zero.mp he).resolve_left (scale_pos v.pt.property).ne'
  obtain ⟨w,hw,_,hs,he⟩ := K v hv hz
  have hw' := X.onto.2.1 hw hu (he.trans e.symm)
  subst w
  exact (Quot.sound hs).symm

theorem join_ball (J : Joins c x i y j F L r) (K : Joins c y j x i L F r)
    (X : Slice x i F r) (Y : Slice y j L r)
    (hx : ∀ u ∈ ball x r, ∀ k, u.pt.val k = 0 → k = i)
    (hy : ∀ v ∈ ball y r, ∀ k, v.pt.val k = 0 → k = j)
    (hd : Disjoint (rawPoint G '' ball x r) (rawPoint G '' ball y r))
    (he : x ∈ trunc _ h ↔ y ∈ trunc _ g)
    (opp : ∀ z, 0 ≤ F.symm z i ↔ L.symm z j ≤ 0)
    (cover : place F '' ball x r ∪ place L '' ball y r = modelBall (x ∈ trunc _ h) r) :
    let U := point c t '' (Body.pt '' ball x r) ∪ point c s '' (Body.pt '' ball y r)
    IsOpen U ∧ ∃ φ : Glued c → V4,
      (∀ u ∈ ball x r, φ (point c t u.pt) = place F u) ∧
      (∀ v ∈ ball y r, φ (point c s v.pt) = place L v) ∧
      Set.BijOn φ U (modelBall (point c t x.pt ∈ boundary c) r) ∧
      ∀ z ∈ U, z ∈ boundary c ↔ point c t x.pt ∈ boundary c ∧ φ z 3 = 0 := by
  intro U
  have hb : point c t x.pt ∈ boundary c ↔ x ∈ trunc _ h := point_boundary c t _
  obtain ⟨ho,φ,hF,hL⟩ := coordinate_descent J K hx hy hd
  refine ⟨ho,φ,hF,hL,?_,?_⟩
  · rw [hb,← cover]
    simp only [U,Set.image_image]
    refine ⟨?_,?_,?_⟩
    · rintro _ (⟨u,hu,rfl⟩|⟨v,hv,rfl⟩)
      · exact .inl ⟨_,hu,(hF _ hu).symm⟩
      · exact .inr ⟨_,hv,(hL _ hv).symm⟩
    · rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩) _ (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩) e
      · rw [hF _ hu,hF _ hv] at e
        rw [X.onto.2.1 hu hv e]
      · rw [hF _ hu,hL _ hv] at e
        exact face_cross K X Y opp hu hv e
      · rw [hL _ hu,hF _ hv] at e
        exact (face_cross K X Y opp hv hu e.symm).symm
      · rw [hL _ hu,hL _ hv] at e
        rw [Y.onto.2.1 hu hv e]
    · rintro _ (⟨u,hu,rfl⟩|⟨v,hv,rfl⟩)
      · exact ⟨_,.inl ⟨_,hu,rfl⟩,hF _ hu⟩
      · exact ⟨_,.inr ⟨_,hv,rfl⟩,hL _ hv⟩
  · simp only [U,Set.image_image]
    rintro _ (⟨u,hu,rfl⟩|⟨v,hv,rfl⟩)
    · rw [hb,hF _ hu,point_boundary]; exact X.bd _ hu
    · rw [hb,he,hL _ hv,point_boundary]; exact Y.bd _ hv



/-- A ball in the original quotient across the unique original face. -/
theorem marked_face_ball (c : Compatible P G) (o : ∀ t, Ordinary (G t))
    (t : T) (i : Idx) (w : Face (G t) i) (hw : ∀ j, w.val j = 0 → j = i) :
    let s := P.mate t i
    let x : Body (G t) (o t) := ⟨⟨w.val,w.property.1⟩⟩
    let w' := (c t i).faceEquiv w
    let y : Body (G s) (o s) := ⟨⟨w'.val,w'.property.1⟩⟩
    ∃ (r : ℝ) (φ : Glued c → V4),
      let U := point c t '' (Body.pt '' ball x r) ∪ point c s '' (Body.pt '' ball y r)
      0 < r ∧ IsOpen U ∧ point c t x.pt ∈ U ∧ φ (point c t x.pt) = pole ∧
      Set.BijOn φ U (modelBall (point c t x.pt ∈ boundary c) r) ∧
      (∀ z ∈ U, z ∈ boundary c ↔ point c t x.pt ∈ boundary c ∧ φ z 3 = 0) ∧
      (∀ a ∈ ball x r, ∀ b ∈ ball x r, Real.cosh (dist a b) =
        -lorentz (φ (point c t a.pt)) (φ (point c t b.pt))) ∧
      (∀ a ∈ ball y r, ∀ b ∈ ball y r, Real.cosh (dist a b) =
        -lorentz (φ (point c s a.pt)) (φ (point c s b.pt))) := by
  intro s x w' y
  have ne : rawPoint G x ≠ rawPoint G y := by
    intro e
    have H := congrArg (fun p : Pieces G => p.2.val) e
    change w.val = w'.val at H
    rcases P.free t i with h|h
    · exact h (congrArg Sigma.fst e.symm)
    · exact h (hw _ (H.symm ▸ w'.property.2))
  obtain ⟨δ,hδ,hd⟩ := raw_disjoint ne
  obtain ⟨F,L,r,hr,hle,X,Y,hx,hy,hm,he,opp,hc⟩ :=
    seam_patch (c t i) x y w.property.2 rfl hw hδ
  have HH (u : Body (G t) (o t)) (v : Body (G s) (o s)) (hz : u.pt.val i = 0)
      (hv : v.pt.val = move (P.label t i) u.pt.val) : Seam c (rawPoint G u) (rawPoint G v) := by
    let a : Face (G t) i := ⟨u.pt.val,u.pt.property,hz⟩
    have eq : rawPoint G v = sidePoint (G := G) s _ ((c t i).faceEquiv a) := by
      exact congrArg (@Sigma.mk T (fun k => Piece (G k)) s) (Subtype.ext hv)
    rw [eq]
    exact .face t i a
  obtain ⟨J,K⟩ := join_pair (r := r) (x := x) (y := y) (c t i) rfl w.property.2 HH hm
  obtain ⟨ho,φ,hF,hL,hb,hb'⟩ := join_ball J K X Y hx hy (hd.mono
    (Set.image_mono (ball_subset_ball hle)) (Set.image_mono (ball_subset_ball hle))) he opp hc
  refine ⟨r,φ,hr,ho,.inl ⟨_,⟨x,mem_ball_self hr,rfl⟩,rfl⟩,
    (hF x (mem_ball_self hr)).trans X.center,hb,hb',?_,?_⟩
  · intro a ha b hb
    rw [hF a ha,hF b hb,X.distance]
  · intro a ha b hb
    rw [hL a ha,hL b hb,Y.distance]

end CFMP7.Frame
