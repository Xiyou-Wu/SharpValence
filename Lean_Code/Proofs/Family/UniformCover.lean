import Lean_Code.Proofs.Family.Deck

/-! Compactness downstairs and deck equivariance give uniform
continuity upstairs, with respect to the actual hyperbolic distances. -/
noncomputable section
namespace CFMPA.Family.Deck
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
variable {W W' : Type} {n : W → V4} {m : W' → V4}

abbrev loc (x : wallRegion n) := identifyH x.val

theorem inducing : IsInducing (loc (n := n)) :=
  identifyHomeo.isInducing.comp IsInducing.subtypeVal

theorem small (g : wallRegion n ≃ₜ wallRegion m) (ε : ℝ) (hε : 0 < ε) (x : wallRegion n) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, dist (loc z) (loc x) < 2*r →
      dist (loc (g z)) (loc (g x)) < ε/2 := by
  have H := ((inducing.continuous.comp g.continuous).tendsto x)
    (Metric.ball_mem_nhds (loc (g x)) (half_pos hε))
  rw [inducing.nhds_eq_comap x,mem_map,mem_comap] at H
  obtain ⟨U,hu,h⟩ := H
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  exact ⟨r/2,half_pos hr,fun z hz => h (show loc z ∈ U from hr'
    (show dist (loc z) (loc x) < r by linarith))⟩

variable {U : Type} [Finite U] {P : Pairing U} {A : U → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}
  {U' : Type} {P' : Pairing U'} {A' : U' → Realization.Gram}
  {c' : Compatible P' A'} {d' : MetricSpace (Glued c')}
  (S : Kojima.Model c d) (T : Kojima.Model c' d') (f : Glued c ≃ₜ Glued c')
  (g : wallRegion S.n ≃ₜ wallRegion T.n) (pg : ∀ a, T.π (g a) = f (S.π a))

include pg in
theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : wallRegion S.n, hypDist x.val y.val < δ →
      hypDist (g x).val (g y).val < ε := by
  letI := glued_compact c
  choose r hr H using small g ε hε
  let B (a : wallRegion S.n) := (loc (n := S.n)) ⁻¹' Metric.ball (loc a) (r a)
  let V (a) := S.π '' B a
  have ho (a) : IsOpen (V a) :=
    S.proj.cover.isOpenMap _ (Metric.isOpen_ball.preimage inducing.continuous)
  have hc : univ ⊆ ⋃ a, V a := by
    intro z _
    obtain ⟨a,rfl⟩ := S.proj.onto z
    exact mem_iUnion.mpr ⟨a,a,Metric.mem_ball_self (hr a),rfl⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover V ho hc
  have hd : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ D, δ ≤ r a := by
    rcases D.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨a,_,ha⟩ := D.exists_min_image r h
    exact ⟨r a,hr a,ha⟩
  obtain ⟨δ,hδ,ha⟩ := hd
  refine ⟨δ,hδ,?_⟩
  intro x y hxy
  obtain ⟨a,ha',u,hu,eu⟩ := mem_iUnion₂.mp (hD (mem_univ (S.π x)))
  obtain ⟨v,e₁,e₂⟩ := pair_move S T f g pg x y u eu.symm
  rw [e₂]
  change dist (loc u) (loc a) < r a at hu
  have hv : dist (loc v) (loc a) < 2*r a := by
    have hh : dist (loc v) (loc u) < δ :=
      (dist_comm _ _).trans_lt (e₁.symm.trans_lt hxy)
    linarith [dist_triangle (loc v) (loc u) (loc a),ha a ha']
  have gu := H a u (by linarith [hr a])
  have gv := H a v hv
  change dist (loc (g u)) (loc (g v)) < ε
  linarith [dist_triangle (loc (g u)) (loc (g a)) (loc (g v)),dist_comm (loc (g a)) (loc (g v))]

end CFMPA.Family.Deck
