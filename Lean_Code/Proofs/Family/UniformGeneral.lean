import Lean_Code.Proofs.Family.Uniform

/-! R2 §7. Coarse Lipschitz bound in any wall-region cover of a compact
space, assuming deck invariance of both hyperbolic distances. -/
noncomputable section
namespace CFMPA.Family.Deck
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set

theorem general {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    {n : I → V4} {m : J → V4} {p : wallRegion n → X} {q : wallRegion m → Y}
    (hp : IsCoveringMap p) (onto : Function.Surjective p)
    (a : ∀ α : wallRegion n ≃ₜ wallRegion n, (∀ z, p (α z) = p z) → ∀ x y,
      hypDist (α x).val (α y).val = hypDist x.val y.val)
    (b : ∀ β : wallRegion m ≃ₜ wallRegion m, (∀ z, q (β z) = q z) → ∀ x y,
      hypDist (β x).val (β y).val = hypDist x.val y.val)
    (f : X ≃ₜ Y) (g : wallRegion n ≃ₜ wallRegion m) (pg : ∀ z, q (g z) = f (p z)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : wallRegion n,
      hypDist (g x).val (g y).val ≤ L * (hypDist x.val y.val + 1) := by
  have move (x y u : wallRegion n) (h : p x = p u) :
      ∃ v : wallRegion n, hypDist x.val y.val = hypDist u.val v.val ∧
        hypDist (g x).val (g y).val = hypDist (g u).val (g v).val := by
    obtain ⟨α,hα,rfl⟩ := transitive hp x u h
    let β := (g.symm.trans α).trans g
    have hβ (z) : q (β z) = q z := by
      change q (g (α (g.symm z))) = _
      rw [pg,hα,← pg,Homeomorph.apply_symm_apply]
    refine ⟨α y,(a α hα x y).symm,?_⟩
    simpa [β] using (b β hβ (g x) (g y)).symm
  let ε : ℝ := 1
  have hε : 0 < ε := one_pos
  choose r hr H using small g ε hε
  let B (a : wallRegion n) := (loc (n := n)) ⁻¹' Metric.ball (loc a) (r a)
  let V (a) := p '' B a
  have ho (a) : IsOpen (V a) :=
    hp.isOpenMap _ (Metric.isOpen_ball.preimage inducing.continuous)
  have hc : univ ⊆ ⋃ a, V a := by
    intro z _
    obtain ⟨a,rfl⟩ := onto z
    exact mem_iUnion.mpr ⟨a,a,Metric.mem_ball_self (hr a),rfl⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover V ho hc
  have hd : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ D, δ ≤ r a := by
    rcases D.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨a,_,ha⟩ := D.exists_min_image r h
    exact ⟨r a,hr a,ha⟩
  obtain ⟨δ,hδ,ha⟩ := hd
  apply coarse g hδ
  intro x y hxy
  obtain ⟨a,ha',u,hu,eu⟩ := mem_iUnion₂.mp (hD (mem_univ (p x)))
  obtain ⟨v,e₁,e₂⟩ := move x y u eu.symm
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
