import Lean_Code.Foundations.Assembly.Descent
import Lean_Code.Foundations.Descent.Marked

namespace CFMP7.Assembly
open Descent Descent.Rigidity Spec
noncomputable section

/-- R1 §7 hypotheses on one connected development. They refer only to
distances, boundary planes and coefficients of marked flags. -/
def DeckData {W : Type} [MetricSpace W] (g : W ≃ₜ W) : Prop :=
  ∃ (d : H → H → ℝ) (dev : W → H) (f : H → H) (L : ℝ)
      (I : Type) (n m : I → V4),
    Distance d ∧ Domain (Set.range dev) ∧ NullAtInfinity (Set.range dev) ∧
    (∀ x y, d (dev x) (dev y) = dist x y) ∧ (∀ z, f (dev z) = dev (g z)) ∧
    1 ≤ L ∧ (∀ x y, dist x y ≤ L * dist (g x) (g y) ∧ dist (g x) (g y) ≤ L * dist x y) ∧
    (∀ i, lorentz (n i) (n i) = 1) ∧ (∀ i, lorentz (m i) (m i) = 1) ∧
    (∀ i, plane (n i) ⊆ Set.range dev) ∧ (∀ i, f '' plane (n i) = plane (m i)) ∧
    ∀ z, MatchedFlags n m (dev z) (dev (g z))

theorem deck_isometry (rig : BKM) {W : Type} [MetricSpace W] {g : W ≃ₜ W}
    (h : DeckData g) : Isometry g := by
  obtain ⟨d,dev,f,L,I,n,m,hd,hk,hz,hi,hf,hL,hb,hn,hm,hp,hq,hflag⟩ := h
  exact isometry_of_deck rig hd hk hz dev rfl hi g hf hL hb hn hm hp hq hflag

variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}

/-- Lengths are distances in the unbounded metric of the corresponding
component, before passing to the base or separating components. -/
def Endpoints (m : Lifts P U E Γ) (l : E → ℝ) : Prop :=
  ∀ a e, ∃ (W : Type) (_ : MetricSpace W) (g : W ≃ₜ W) (x y : W),
    DeckData g ∧ l e = dist x y ∧ l (m.act a e) = dist (g x) (g y)

theorem invariant (rig : BKM) {m : Lifts P U E Γ} {l : E → ℝ} (h : Endpoints m l)
    (a : Γ) (e : E) : l (m.act a e) = l e := by
  obtain ⟨W,hw,g,x,y,hg,hx,hy⟩ := h a e
  rw [hy,hx,(deck_isometry rig hg).dist_eq]


def FibreCharts {M Z : Type} [MetricSpace Z] (q : Z → M) : Prop :=
  ∀ x x', q x = q x' → ∃ (W : Type) (_ : MetricSpace W) (g : W ≃ₜ W)
    (j : W → Z) (u : W), DeckData g ∧ j u = x ∧ j (g u) = x' ∧
    (∀ v, q (j (g v)) = q (j v)) ∧ (∀ v w, dist (j v) (j w) = min (dist v w) 1) ∧
    ∀ y, y ∉ Set.range j → ∀ v, dist (j v) y = 2

theorem projection (rig : BKM) {M Z : Type} [MetricSpace Z] [TopologicalSpace M]
    {q : Z → M} (cov : IsCoveringMap q) (surj : Function.Surjective q)
    (h : FibreCharts q) : IsometricProjection q := by
  refine ⟨surj,cov.continuous,cov.isOpenMap,cov.isLocalHomeomorph.isLocallyInjective,?_⟩
  intro x x' y he
  obtain ⟨W,hw,g,j,u,hg,rfl,rfl,hq,hi,hout⟩ := h x x' he
  by_cases hy : y ∈ Set.range j
  · obtain ⟨v,rfl⟩ := hy
    exact ⟨j (g v),hq v,by rw [hi,hi,(deck_isometry rig hg).dist_eq]⟩
  · exact ⟨y,rfl,by rw [hout y hy, hout y hy]⟩

def CoverData {G : T → Realization.Gram} (c : Realization.Compatible P G) : Prop :=
  ∃ (Z : Type) (_ : MetricSpace Z) (q : Z → Realization.Glued c),
    IsCoveringMap q ∧ Function.Surjective q ∧ FibreCharts q ∧
    LiftPieces c q ∧ ∀ z, LocalChart (q ⁻¹' boundary c) z

theorem develops (rig : BKM) {G : T → Realization.Gram} {c : Realization.Compatible P G}
    (h : CoverData c) : Develops c := by
  obtain ⟨Z,hZ,q,cov,surj,hf,hp,hc⟩ := h
  exact ⟨Z,hZ,q,projection rig cov surj hf,hp,hc⟩

end
end CFMP7.Assembly
