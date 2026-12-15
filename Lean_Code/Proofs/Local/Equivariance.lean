import Lean_Code.Proofs.Local.Straighten

/-! R2 §12. The recovered Lorentz transformation has the same
conjugation action on deck groups as the original lift. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
variable {W U : Type} {n : W → V4} {m : U → V4}
  {g : wallRegion n ≃ₜ wallRegion m} {q : W ≃ U} {L : V4 ≃ₗ[ℝ] V4}

theorem time_positive (hn : WallNormals n) (a : Tile n) {z : V4}
    (unit : lorentz z z = -1) (neg : ∀ i, lorentz z (n i) ≤ 0) : 0 < z 0 := by
  let u := n (a.label 0) + n (a.label 1)
  have pu : 0 < u 0 := (hn.2 _ _ (a.inj.ne (by decide : (0:Idx) ≠ 1))).2
  have uu : lorentz u u ≤ 0 := by
    unfold u
    rw [lorentz_add,lorentz_swap _ (_+_),lorentz_add,lorentz_swap (n _) (_+_),
      lorentz_add,a.product,a.product,a.product,a.product,a.A.diag,a.A.diag]
    linarith [a.A.off 0 1 (by decide),a.A.off 1 0 (by decide)]
  have uz : lorentz u z ≤ 0 := by
    rw [lorentz_add,lorentz_swap _ z,lorentz_swap _ z]
    exact add_nonpos (neg _) (neg _)
  have eq : 2 * u 0 * z 0 * (-lorentz u z) + (z 0)^2 * lorentz u u - (u 0)^2 =
      (u 0*z 1-z 0*u 1)^2 + (u 0*z 2-z 0*u 2)^2 + (u 0*z 3-z 0*u 3)^2 := by
    unfold lorentz at *
    linear_combination -(u 0)^2 * unit
  have hp : 0 < 2 * u 0 * z 0 * (-lorentz u z) := by
    linarith only [eq,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (z 0)) uu,sq_pos_of_pos pu,
      sq_nonneg (u 0*z 1-z 0*u 1),sq_nonneg (u 0*z 2-z 0*u 2),sq_nonneg (u 0*z 3-z 0*u 3)]
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hp (neg_nonneg.mpr uz)) (by positivity)

theorem LinearLift.region (h : LinearLift g q L) (hm : WallNormals m) (b : Tile m)
    (x : wallRegion n) : ∃ y : wallRegion m, L (vec x) = vec y := by
  have neg (j) : lorentz (L (vec x)) (m j) ≤ 0 := by
    obtain ⟨i,rfl⟩ := q.surjective j
    rw [← h.col,h.iso]
    exact x.property i
  have unit := (h.iso (vec x) _).trans x.val.property.1
  exact ⟨⟨⟨_,unit,time_positive hm b unit neg⟩,neg⟩,rfl⟩

theorem LinearLift.realize (h : LinearLift g q L) (hn : WallNormals n) (hm : WallNormals m)
    (a : Tile n) (b : Tile m) :
    ∃ r : wallRegion n ≃ₜ wallRegion m, ∀ x, L (vec x) = vec (r x) := by
  choose r hr using h.region hm b
  choose s hs using h.symm.region hn a
  refine ⟨⟨⟨r,s,?_,?_⟩,?_,?_⟩,hr⟩
  · intro x
    apply Subtype.ext; apply Subtype.ext
    change vec (s (r x)) = _
    rw [← hs,← hr,L.symm_apply_apply]
  · intro x
    apply Subtype.ext; apply Subtype.ext
    change vec (r (s x)) = _
    rw [← hr,← hs,L.apply_symm_apply]
  · apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun x => vec (r x))
    simp_rw [← hr]
    exact L.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  · apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun x => vec (s x))
    simp_rw [← hs]
    exact L.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp continuous_subtype_val)

theorem LinearLift.conjugate (h : LinearLift g q L) (hn : WallNormals n) (hm : WallNormals m)
    (a : Tile n) (b : Tile m) (ha : Ordinary a.A)
    (α : wallRegion n ≃ₜ wallRegion n) (β : wallRegion m ≃ₜ wallRegion m)
    (A B : V4 ≃ₗ[ℝ] V4) (ia : ∀ x y, lorentz (A x) (A y) = lorentz x y)
    (ib : ∀ x y, lorentz (B x) (B y) = lorentz x y)
    (ea : ∀ x, A (vec x) = vec (α x)) (eb : ∀ x, B (vec x) = vec (β x))
    (conj : ∀ x, g (α x) = β (g x)) : ∀ z, L (A z) = B (L z) := by
  have col (i) : L (A (n i)) = B (L (n i)) := by
    obtain ⟨j,hj⟩ := wall_map hn hn a α A ia ea i
    obtain ⟨k,hk⟩ := wall_map hm hm b β B ib eb (q i)
    obtain ⟨x,hx⟩ := plane_point (hn.1 i)
    let u : wallRegion n := ⟨x,hn.boundary.2 i hx⟩
    have hu : (α u).val ∈ plane (n j) := by
      change lorentz (vec (α u)) _ = 0
      rw [hj,← ea,ia]
      exact hx
    have hv := (h.plane_iff j _).mp hu
    rw [conj] at hv
    have hw : (β (g u)).val ∈ plane (m k) := by
      change lorentz (vec (β (g u))) _ = 0
      rw [hk,← eb,ib]
      exact (h.plane_iff i _).mp hx
    have he : q j = k := by
      by_contra ne
      exact Set.disjoint_left.mp (hm.boundary.1 ne) hv hw
    rw [← hj,h.col,h.col,he,hk]
  intro z
  rw [a.coord_expansion ha z,map_sum,map_sum,map_sum,map_sum]
  simp only [map_smul,col]

variable {X Y : Type} {P : Pairing X} {Q : Pairing Y} {A : X → Realization.Gram}
    {B : Y → Realization.Gram} {c : Compatible P A} {e : Compatible Q B}
    {d : MetricSpace (Glued c)} {d' : MetricSpace (Glued e)}

theorem deck_linear (S : Model c d) (a : wallRegion S.n ≃ₜ wallRegion S.n)
    (ha : ∀ x, S.π (a x) = S.π x) (j : S.J) :
    ∃ A : V4 ≃ₗ[ℝ] V4, (∀ x y, lorentz (A x) (A y) = lorentz x y) ∧
      ∀ x, A (vec x) = vec (a x) := by
  apply radial_extension S.hn S.hn (S.t j) (S.t j) (S.ord _) (S.ord _) a
  intro x
  exact Filter.Eventually.of_forall fun y => by
    have H := (hyp_distance (a x).val (a y).val).2
    rw [Family.Deck.isometry S a ha,(hyp_distance _ _).2] at H
    exact (neg_inj.mp H).symm

theorem common_action (S : Model c d) (T : Model e d') (f : Glued c ≃ₜ Glued e)
    (g r : wallRegion S.n ≃ₜ wallRegion T.n) (pg : ∀ a, T.π (g a) = f (S.π a))
    {q : S.I ≃ T.I} {L : V4 ≃ₗ[ℝ] V4} (h : LinearLift g q L)
    (hr : ∀ x, L (vec x) = vec (r x)) :
    Descent.Marking.CommonAction S.π T.π g r := by
  intro x y he
  obtain ⟨a,ha,ea⟩ := Family.Deck.transitive S.proj.cover x y he
  let b := (g.symm.trans a).trans g
  have hb (z) : T.π (b z) = T.π z := by
    change T.π (g (a (g.symm z))) = _
    rw [pg,ha,← pg,Homeomorph.apply_symm_apply]
  obtain ⟨j,_,_⟩ := S.decomp.cover x.val x.property
  obtain ⟨k,_,_⟩ := T.decomp.cover _ (g x).property
  obtain ⟨A,ia,sa⟩ := deck_linear S a ha j
  obtain ⟨B,ib,sb⟩ := deck_linear T b hb k
  have conj (x) : g (a x) = b (g x) := by simp [b]
  have commute := h.conjugate S.hn T.hn (S.t j) (T.t k) (S.ord _) a b A B ia ib sa sb conj
  refine ⟨B.toLinearMap,fun z => ib _ _,?_,?_,?_⟩
  · change B (vec (g x)) = vec (g y)
    rw [sb,← conj,ea]
  · change B (vec (r x)) = vec (r y)
    rw [← hr,← commute,sa,ea,hr]
  · intro u v he
    have eq : b u = v := Subtype.ext (Subtype.ext ((sb u).symm.trans he))
    exact (hb u).symm.trans (congrArg _ eq)

end CFMPA.Kojima
