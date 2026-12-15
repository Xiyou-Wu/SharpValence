import Lean_Code.Foundations.Geometry.FaceBall
import Lean_Code.Foundations.Descent.RoundDef

noncomputable section
namespace CFMP7.Frame
open Realization Hyperbolic Spec Metric Real Filter
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}
  {t s : T} {i j : Idx} {h : Ordinary (G t)} {g : Ordinary (G s)}
  {r : ℝ} {x : Body (G t) h} {y : Body (G s) g}
  {c : Compatible P G} {φ : Glued c → V4}

private theorem readable_side
    (hd : ∀ a ∈ ball x r, ∀ b ∈ ball x r, cosh (dist a b) =
      -lorentz (φ (point c t a.pt)) (φ (point c t b.pt)))
    (s : T) (z : Piece (G s)) (hz : (⟨s,z⟩ : Pieces G) ∈ rawPoint G '' ball x r) :
    ∃ W : Set (Piece (G s)), IsOpen W ∧ z ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, -lorentz (φ (point c s a)) (φ (point c s b)) =
        distCosh (G s) a.val b.val := by
  let m := @Sigma.mk T (fun t => Piece (G t)) s
  refine ⟨m ⁻¹' (rawPoint G '' ball x r),(raw_open _ _).preimage continuous_sigmaMk,hz,?_⟩
  rintro a ⟨u,hu,he⟩ b ⟨v,hv,hf⟩
  have ht : t = s := congrArg Sigma.fst he
  have hw : u.pt.val = a.val := congrArg (fun p : Pieces G => p.2.val) he
  have hz : v.pt.val = b.val := congrArg (fun p : Pieces G => p.2.val) hf
  have h1 : point c t u.pt = point c s a := congrArg (Quot.mk (Seam c)) he
  have h2 : point c t v.pt = point c s b := congrArg (Quot.mk (Seam c)) hf
  rw [← h1,← h2,← hd _ hu _ hv,cosh_dist,hw,hz,ht]
  rfl

private theorem compact_side
    (hr : 0 < r) (hc : φ (point c t x.pt) = pole)
    (hd : ∀ a ∈ ball x r, ∀ b ∈ ball x r, cosh (dist a b) =
      -lorentz (φ (point c t a.pt)) (φ (point c t b.pt)))
    (s : ℝ) (hs : 0 < s) (hsr : s < r) :
    let U := point c t '' (Body.pt '' ball x r)
    ∃ K : Set (Glued c), IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, φ z 0 ≤ cosh s → z ∈ K := by
  intro U
  have H : Continuous (rawPoint G (t := t) (h := h)) :=
    continuous_sigmaMk.comp (chartHomeomorph _ _).symm.continuous
  let f (u : Body (G t) h) := point c t u.pt
  have hf : Continuous f := continuous_quot_mk.comp H
  refine ⟨f '' closedBall x s,isClosed_closedBall.isCompact.image hf,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,closedBall_subset_ball hsr hu,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ hh
    refine ⟨u,?_,rfl⟩
    have H : cosh (dist u x) = φ (point c t u.pt) 0 := by
      rw [hd _ hu _ (mem_ball_self hr),hc]
      simp [lorentz,pole]
    exact le_of_not_gt fun h => hh.not_gt (H ▸ (Descent.cosh_lt hs.le dist_nonneg).mpr h)

theorem single_round (c : Compatible P G) (o : ∀ t, Ordinary (G t))
    (t : T) (i : Idx) (w : Face (G t) i) (hw : ∀ j, w.val j = 0 → j = i) :
    Descent.Round c (point c t ⟨w.val,w.property.1⟩) := by
  let s := P.mate t i
  let x : Body (G t) (o t) := ⟨⟨w.val,w.property.1⟩⟩
  let w' := (c t i).faceEquiv w
  let y : Body (G s) (o s) := ⟨⟨w'.val,w'.property.1⟩⟩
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
  have hxD (a) (ha : a ∈ ball x r) (b) (hb : b ∈ ball x r) :
      cosh (dist a b) = -lorentz (φ (point c t a.pt)) (φ (point c t b.pt)) := by
    rw [hF _ ha,hF _ hb,X.distance]
  have hyD (a) (ha : a ∈ ball y r) (b) (hb : b ∈ ball y r) :
      cosh (dist a b) = -lorentz (φ (point c s a.pt)) (φ (point c s b.pt)) := by
    rw [hL _ ha,hL _ hb,Y.distance]
  have hx0 := (hF x (mem_ball_self hr)).trans X.center
  have hy0 := (hL y (mem_ball_self hr)).trans Y.center
  refine ⟨r,_,φ,hr,ho,.inl ⟨_,⟨x,mem_ball_self hr,rfl⟩,rfl⟩,hx0,hb,hb',?_,?_⟩
  · rintro a z (⟨_,⟨u,hu,rfl⟩,e⟩|⟨_,⟨v,hv,rfl⟩,e⟩)
    · rcases J.lift hx hu (w := ⟨a,z⟩) e with hh|⟨v,hv,hh,_⟩
      · exact readable_side hxD a z ⟨u,hu,hh⟩
      · exact readable_side hyD a z ⟨v,hv,hh⟩
    · rcases K.lift hy hv (w := ⟨a,z⟩) e with hh|⟨u,hu,hh,_⟩
      · exact readable_side hyD a z ⟨v,hv,hh⟩
      · exact readable_side hxD a z ⟨u,hu,hh⟩
  · intro l hl hlr
    obtain ⟨A,hA,hA',ha⟩ := compact_side hr hx0 hxD l hl hlr
    obtain ⟨B,hB,hB',hb⟩ := compact_side hr hy0 hyD l hl hlr
    refine ⟨A ∪ B,hA.union hB,Set.union_subset_union hA' hB',?_⟩
    rintro z (h|h) hz
    · exact .inl (ha _ h hz)
    · exact .inr (hb _ h hz)

private theorem no_seam (c : Compatible P G) {u : Body (G t) h}
    (hu : ∀ i, 0 < u.pt.val i) {w : Pieces G}
    (e : point c t u.pt = Quot.mk (Seam c) w) : rawPoint G u = w := by
  have hh : regular (rawPoint G u) := fun i _ hi _ => ((hu i).ne' hi).elim
  rcases (regular_fiber c hh).mp e with h|h
  · exact h
  · have aux {a b : Pieces G} (h : Seam c a b) : ∃ k, a.2.val k = 0 := by
      cases h with | face t i x => exact ⟨i,x.property.2⟩
    obtain ⟨k,hk⟩ := aux h
    exact ((hu k).ne' hk).elim

theorem interior_round (c : Compatible P G) (x : Body (G t) h)
    (hx : ∀ j, 0 < x.pt.val j) : Descent.Round c (point c t x.pt) := by
  obtain ⟨r,F,hr,h0,hb,hb',hd⟩ := local_chart x hx
  have ho : ∃ d : ℝ, 0 < d ∧ ∀ u ∈ ball x d, ∀ j, 0 < u.pt.val j := by
    apply Metric.eventually_nhds_iff.mp
    apply Filter.eventually_all.mpr
    intro j
    have hc : Continuous (fun y : Body (G t) h => y.pt.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp (chartHomeomorph _ _).symm.continuous)
    exact (hc.tendsto x).eventually (eventually_gt_nhds (hx j))
  obtain ⟨d,hp,hpos⟩ := ho
  let s := min d r
  have hs : 0 < s := lt_min hp hr
  have hsr : s ≤ r := min_le_right _ _
  have mem {u} (hu : u ∈ ball x s) : u ∈ ball x r := ball_subset_ball hsr hu
  have lift {u} (hu : u ∈ ball x s) {w : Pieces G}
      (e : point c t u.pt = Quot.mk (Seam c) w) : rawPoint G u = w :=
    no_seam c (hpos u (ball_subset_ball (min_le_left d r) hu)) e
  let U := point c t '' (Body.pt '' ball x s)
  have hopen : IsOpen U := by
    have eq : Quot.mk (Seam c) ⁻¹' U = rawPoint G '' ball x s := by
      ext w
      constructor
      · rintro ⟨_,⟨u,hu,rfl⟩,e⟩
        exact ⟨u,hu,lift hu e⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
    change IsOpen (Quot.mk (Seam c) ⁻¹' U)
    rw [eq]
    exact raw_open _ _
  have chooseF (z : Glued c) : ∃ w : V4, ∀ u ∈ ball x s, point c t u.pt = z → w = F u := by
    by_cases hz : z ∈ U
    · obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := hz
      exact ⟨F u,fun v _ e => congrArg F (raw_inj (lift hu (w := rawPoint G v) e.symm))⟩
    · exact ⟨pole,fun u hu e => (hz ⟨_,⟨u,hu,rfl⟩,e⟩).elim⟩
  choose φ H using chooseF
  have hF (u) (hu : u ∈ ball x s) : φ (point c t u.pt) = F u := H _ _ hu rfl
  have hφ : φ (point c t x.pt) = pole := (hF _ (mem_ball_self hs)).trans h0
  have hh (u) (hu : u ∈ ball x s) (v) (hv : v ∈ ball x s) :
      cosh (dist u v) = -lorentz (φ (point c t u.pt)) (φ (point c t v.pt)) := by
    rw [hF _ hu,hF _ hv]
    exact hd _ (mem hu) _ (mem hv)
  have H0 (u) (hu : u ∈ ball x r) : cosh (dist u x) = F u 0 := by
    rw [hd _ hu _ (mem_ball_self hr),h0]
    simp [lorentz]
  have bd : point c t x.pt ∈ boundary c ↔ x ∈ trunc _ h := point_boundary _ _ _
  refine ⟨s,U,φ,hs,hopen,⟨_,⟨x,mem_ball_self hs,rfl⟩,rfl⟩,hφ,⟨?_,?_,?_⟩,?_,?_,
    compact_side hs hφ hh⟩
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [hF _ hu,bd]
    obtain ⟨a,b,_,e⟩ := hb.1 (mem hu)
    exact ⟨a,b,by rw [← H0 _ (mem hu)]; exact (Descent.cosh_lt dist_nonneg hs.le).mpr hu,e⟩
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ he
    rw [hF _ hu,hF _ hv] at he
    rw [hb.2.1 (mem hu) (mem hv) he]
  · intro z hz
    rw [bd] at hz
    obtain ⟨a,b,l,e⟩ := hz
    have hle : cosh s ≤ cosh r := le_of_not_gt fun hlt =>
      hsr.not_gt ((Descent.cosh_lt hr.le hs.le).mp hlt)
    obtain ⟨u,hu,rfl⟩ := hb.2.2 (show z ∈ modelBall (x ∈ trunc _ h) r from
      ⟨a,b,l.trans_le hle,e⟩)
    have hsmall : u ∈ ball x s := (Descent.cosh_lt dist_nonneg hs.le).mp (by rwa [H0 u hu])
    exact ⟨_,⟨_,⟨u,hsmall,rfl⟩,rfl⟩,hF u hsmall⟩
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [bd,hF _ hu,point_boundary]
    exact hb' _ (mem hu)
  · rintro a z ⟨_,⟨u,hu,rfl⟩,e⟩
    exact readable_side hh a z ⟨u,hu,lift hu e⟩

theorem regular_round (c : Compatible P G) (o : ∀ t, Ordinary (G t))
    (t : T) (x : Piece (G t)) (hr : regular (⟨t,x⟩ : Pieces G)) :
    Descent.Round c (point c t x) := by
  by_cases he : ∃ i, x.val i = 0
  · obtain ⟨i,hi⟩ := he
    exact single_round c o t i ⟨x.val,x.property,hi⟩ (fun j hj => hr j i hj hi)
  · exact interior_round c (show Body (G t) (o t) from ⟨x⟩)
      fun i => (x.property.nonneg i).lt_of_ne (Ne.symm (fun h => he ⟨i,h⟩))

end CFMP7.Frame
