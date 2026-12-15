import Lean_Code.Foundations.Assembly.Rigid
import Lean_Code.Foundations.Descent.BoundaryDeck

/-! R1 §7. Both actual consumers of rigidity use only the marked
self-map of the ideal set. BoundaryRigidity is still an open obligation. -/

namespace CFMP7.Assembly
open Spec Descent Descent.Rigidity
noncomputable section

/-- Only onto bilipschitz maps with the specified plane incidence
are tested. There is no ambient extension or distance approximation
in the desired conclusion. -/
def BoundaryRigidity : Prop :=
  ∀ (d : H → H → ℝ) (K : Set H), Distance d → Domain K → NullAtInfinity K →
    ∀ (f : H → H) (L : ℝ), f '' K = K → 1 ≤ L →
      (∀ x ∈ K, ∀ y ∈ K, d x y ≤ L * d (f x) (f y) ∧ d (f x) (f y) ≤ L * d x y) →
    ∀ (I : Type) (n m : I → V4),
      (∀ i, lorentz (n i) (n i) = 1) → (∀ i, lorentz (m i) (m i) = 1) →
      (∀ i, plane (n i) ⊆ K) → (∀ i, f '' plane (n i) = plane (m i)) →
      IdealMatch K n m

theorem deck_of_boundary (rig : BoundaryRigidity) {W : Type} [MetricSpace W]
    {g : W ≃ₜ W} (h : DeckData g) : Isometry g := by
  obtain ⟨d,dev,f,L,I,n,m,hd,hk,hz,hi,hf,hL,hb,hn,hm,hp,hq,hflag⟩ := h
  have onto : f '' Set.range dev = Set.range dev := by
    rw [← Set.range_comp,show f ∘ dev = dev ∘ g from funext hf,
      Function.Surjective.range_comp g.surjective]
  have bound : IdealMatch (Set.range dev) n m := by
    refine rig d _ hd hk hz f L onto hL ?_ I n m hn hm hp hq
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [hf,hf,hi,hi]
    exact hb x y
  have approx := approx_of_ideal_match hd hn hm dev g.toEquiv hf hp hq hflag bound
  obtain ⟨G,iso,_,_,agree⟩ := exact_of_approximation hd hn hm hp hq approx dev g hflag
  exact isometry_of_agreement dev hi g G iso agree

theorem invariant_of_boundary (rig : BoundaryRigidity) {T U E Γ : Type} [Fintype T]
    {P : Realization.Pairing T} {m : Lifts P U E Γ} {l : E → ℝ} (h : Endpoints m l)
    (a : Γ) (e : E) : l (m.act a e) = l e := by
  obtain ⟨W,hw,g,x,y,hg,hx,hy⟩ := h a e
  rw [hy,hx,(deck_of_boundary rig hg).dist_eq]

theorem projection_of_boundary (rig : BoundaryRigidity) {M Z : Type}
    [MetricSpace Z] [TopologicalSpace M] {q : Z → M} (cov : IsCoveringMap q)
    (surj : Function.Surjective q) (h : FibreCharts q) : IsometricProjection q := by
  refine ⟨surj,cov.continuous,cov.isOpenMap,cov.isLocalHomeomorph.isLocallyInjective,?_⟩
  intro x x' y he
  obtain ⟨W,hw,g,j,u,hg,rfl,rfl,hq,hi,hout⟩ := h x x' he
  by_cases hy : y ∈ Set.range j
  · obtain ⟨v,rfl⟩ := hy
    exact ⟨j (g v),hq v,by rw [hi,hi,(deck_of_boundary rig hg).dist_eq]⟩
  · exact ⟨y,rfl,by rw [hout y hy, hout y hy]⟩

theorem develops_of_boundary (rig : BoundaryRigidity) {T : Type}
    {P : Realization.Pairing T} {G : T → Realization.Gram} {c : Realization.Compatible P G}
    (h : CoverData c) : Develops c := by
  obtain ⟨Z,hZ,q,cov,surj,hf,hp,hc⟩ := h
  exact ⟨Z,hZ,q,projection_of_boundary rig cov surj hf,hp,hc⟩

end
end CFMP7.Assembly
