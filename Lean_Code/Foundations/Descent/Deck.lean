import Lean_Code.Foundations.Descent.Metric
import Lean_Code.Foundations.Descent.Fiber
import Mathlib.Topology.Homotopy.Lifting

/-! R1 §7. Topological descent on a connected component. -/

namespace CFMP7.Descent
section
variable {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M] {p : Z → M}

/-- A lift over a connected parameter space, even a closed simplex, is
determined at a single point. This avoids an open-to-closed extension step. -/
theorem deck_parameter (cov : IsCoveringMap p) {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (g : Z ≃ₜ Z) (hg : p ∘ g = p)
    {a b : T → Z} (ha : Continuous a) (hb : Continuous b)
    (h : p ∘ a = p ∘ b) {t : T} (ht : g (a t) = b t) :
    ∀ s, g (a s) = b s := by
  have he : p ∘ (g ∘ a) = p ∘ b := by rw [← Function.comp_assoc, hg, h]
  exact congrFun (cov.eq_of_comp_eq (g.continuous.comp ha) hb he t ht)

variable [SimplyConnectedSpace Z] [LocPathConnectedSpace Z]

theorem deck_transitive (cov : IsCoveringMap p) {u v : Z} (h : p u = p v) :
    ∃ g : Z ≃ₜ Z, p ∘ g = p ∧ g u = v := by
  let P : C(Z, M) := ⟨p, cov.continuous⟩
  obtain ⟨g, ⟨gu, pg⟩, _⟩ := cov.existsUnique_continuousMap_lifts P u v h.symm
  obtain ⟨k, ⟨kv, pk⟩, _⟩ := cov.existsUnique_continuousMap_lifts P v u h
  change p ∘ g = p at pg
  change p ∘ k = p at pk
  have kg : k ∘ g = id := cov.eq_of_comp_eq (k.continuous.comp g.continuous)
    continuous_id (by rw [← Function.comp_assoc, pk, pg, Function.comp_id]) u
    (by simp only [Function.comp_apply, gu, kv, id_eq])
  have gk : g ∘ k = id := cov.eq_of_comp_eq (g.continuous.comp k.continuous)
    continuous_id (by rw [← Function.comp_assoc, pg, pk, Function.comp_id]) v
    (by simp only [Function.comp_apply, kv, gu, id_eq])
  exact ⟨⟨⟨g, k, congrFun kg, congrFun gk⟩, g.continuous, k.continuous⟩, pg, gu⟩

/-- Two lifts over a connected closed flag differ by a *single* deck map. -/
theorem flag_transitive (cov : IsCoveringMap p) {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (t : T) {a b : T → Z} (ha : Continuous a)
    (hb : Continuous b) (h : p ∘ a = p ∘ b) :
    ∃ g : Z ≃ₜ Z, p ∘ g = p ∧ ∀ s, g (a s) = b s := by
  obtain ⟨g, pg, ht⟩ := deck_transitive cov (congrFun h t)
  exact ⟨g, pg, deck_parameter cov g pg ha hb h ht⟩

/-- Deck-invariant continuous functions descend in the original topology. -/
theorem continuous_descent (cov : IsCoveringMap p) (surj : Function.Surjective p)
    {V : Type*} [TopologicalSpace V] {f : Z → V} (hf : Continuous f)
    (inv : ∀ g : Z ≃ₜ Z, p ∘ g = p → ∀ u, f (g u) = f u) :
    ∃! F : M → V, Continuous F ∧ F ∘ p = f := by
  let Γ := {g : Z ≃ₜ Z // p ∘ g = p}
  have trans : ∀ u v, p u = p v → ∃ g : Γ, g.val u = v := by
    intro u v h
    obtain ⟨g, hg, gu⟩ := deck_transitive cov h
    exact ⟨⟨g,hg⟩,gu⟩
  obtain ⟨F, hF, uniq⟩ := descend p surj (fun g : Γ => ⇑g.val) trans f
    (fun g => inv g.val g.property)
  have he : F ∘ p = f := funext hF
  exact ⟨F, ⟨(cov.isQuotientMap surj).continuous_iff.mpr (he.symm ▸ hf), he⟩,
    fun F' h => uniq F' (congrFun h.2)⟩

theorem orbit_iff (cov : IsCoveringMap p) (u v : Z) :
    (∃ g : Z ≃ₜ Z, p ∘ g = p ∧ g u = v) ↔ p u = p v := by
  refine ⟨?_, deck_transitive cov⟩
  rintro ⟨g, hg, rfl⟩
  exact (congrFun hg u).symm

omit [SimplyConnectedSpace Z] [LocPathConnectedSpace Z] in
/-- The quotient by fibers (equivalently, by deck orbits via orbit_iff)
is canonically homeomorphic to the prescribed target. -/
theorem quotient_base (cov : IsCoveringMap p) (surj : Function.Surjective p) :
    ∃ e : Quotient (Setoid.ker p) ≃ₜ M, ∀ z, e (Quotient.mk _ z) = p z :=
  ⟨Topology.IsQuotientMap.homeomorph (f := (⟨p, cov.continuous⟩ : C(Z,M)))
    (cov.isQuotientMap surj), fun _ => rfl⟩

end


/-- The submetry for the original topology follows from isometry of each
deck transformation. No group action on the base is needed. -/
theorem projection_of_cover {Z M : Type*} [MetricSpace Z] [TopologicalSpace M]
    [SimplyConnectedSpace Z] [LocPathConnectedSpace Z] {p : Z → M}
    (cov : IsCoveringMap p) (surj : Function.Surjective p)
    (iso : ∀ g : Z ≃ₜ Z, p ∘ g = p → Isometry g) :
    IsometricProjection p := by
  refine ⟨surj, cov.continuous, cov.isOpenMap, cov.isLocalHomeomorph.isLocallyInjective, ?_⟩
  intro x x' y he
  obtain ⟨g, pg, gx⟩ := deck_transitive cov he
  exact ⟨g y, congrFun pg y, gx ▸ (iso g pg).dist_eq x y⟩

end CFMP7.Descent


