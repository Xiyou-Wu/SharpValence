import Lean_Code.Foundations.Shared.Chart
import Lean_Code.Foundations.Descent.Metric

/-! R1 §7. Descend balls and closed half-balls by shrinking upstairs.
The coordinates on the base retain the exact truncation locus. -/

namespace CFMP7.Descent
open CFMP7.Spec Metric

theorem cosh_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.cosh x < Real.cosh y ↔ x < y := by
  have pos (t : ℝ) (ht : 0 < t) : 0 < Real.sinh t := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
  have mono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Real.cosh a < Real.cosh b := by
    let u := (b + a) / 2
    let v := (b - a) / 2
    have hu := pos u (by unfold u; linarith)
    have hv := pos v (by unfold v; linarith)
    have h := mul_pos hu hv
    rw [show a = u-v by unfold u v; ring, show b = u+v by unfold u v; ring,
      Real.cosh_sub, Real.cosh_add]
    linarith
  refine ⟨?_, mono hx⟩
  intro h
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · exact hxy
  · exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (mono hy hyx)).elim

/-- The submetry's local section is forced on the entire smaller ball. -/
theorem IsometricProjection.chart {Z M : Type} [MetricSpace Z] [TopologicalSpace M]
    {p : Z → M} (h : IsometricProjection p) {bd : Set M} {c : Z}
    (chart : LocalChart (p ⁻¹' bd) c) :
    letI := h.metric
    LocalChart bd (p c) := by
  classical
  letI := h.metric
  obtain ⟨a, φ, ha, hc, hbij, hbd, hdist⟩ := chart
  obtain ⟨R, hR, hloc⟩ := h.local_isometry c
  let r := min a R
  have hr : 0 < r := lt_min ha hR
  have hra : r ≤ a := min_le_left _ _
  have sub : ball c r ⊆ ball c a := ball_subset_ball hra
  obtain ⟨im, eqdist⟩ := hloc r (min_le_right _ _)
  have inj : Set.InjOn p (ball c r) := by
    intro x hx y hy he
    apply eq_of_dist_eq_zero
    rw [← eqdist _ hx _ hy, he, dist_self]
  have lift (y : M) : ∃ z, p z = y ∧ (y ∈ ball (p c) r → z ∈ ball c r) := by
    by_cases hy : y ∈ ball (p c) r
    · obtain ⟨z, hz, he⟩ : y ∈ p '' ball c r := im.symm ▸ hy
      exact ⟨z, he, fun _ => hz⟩
    · obtain ⟨z, he⟩ := h.onto y
      exact ⟨z, he, fun h' => (hy h').elim⟩
  choose L hL hL' using lift
  have sec (z : Z) (hz : z ∈ ball c r) : L (p z) = z :=
    inj (hL' _ (im ▸ Set.mem_image_of_mem p hz)) hz (hL _)
  have small (z : Z) (hz : z ∈ ball c a) : z ∈ ball c r ↔ φ z 0 < Real.cosh r := by
    have he := hdist z hz c (mem_ball_self ha)
    rw [hc] at he
    simp [lorentz] at he
    rw [mem_ball, ← cosh_lt dist_nonneg hr.le, he]
  refine ⟨r, φ ∘ L, hr, by rw [Function.comp_apply, sec _ (mem_ball_self hr), hc],
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    have hz := hL' y hy
    obtain ⟨hu, h0, _, half⟩ := hbij.mapsTo (sub hz)
    exact ⟨hu, h0, (small _ (sub hz)).mp hz, half⟩
  · intro x hx y hy he
    have eqL := hbij.injOn (sub (hL' x hx)) (sub (hL' y hy)) he
    exact (hL x).symm.trans ((congrArg p eqL).trans (hL y))
  · intro u hu
    have le : Real.cosh r ≤ Real.cosh a := by
      by_contra! hlt
      exact hra.not_gt ((cosh_lt ha.le hr.le).mp hlt)
    obtain ⟨z, hz, he⟩ := hbij.surjOn (show u ∈ modelBall (c ∈ p ⁻¹' bd) a from
      ⟨hu.1, hu.2.1, hu.2.2.1.trans_le le, hu.2.2.2⟩)
    have hzr := (small z hz).mpr (by rw [he]; exact hu.2.2.1)
    exact ⟨p z, im ▸ Set.mem_image_of_mem p hzr, by rw [Function.comp_apply, sec _ hzr, he]⟩
  · intro y hy
    have he := hbd (L y) (sub (hL' y hy))
    rw [Set.mem_preimage, hL] at he
    exact he
  · intro y hy z hz
    have he := eqdist _ (hL' y hy) _ (hL' z hz)
    rw [hL, hL] at he
    rw [he]
    exact hdist _ (sub (hL' y hy)) _ (sub (hL' z hz))

theorem IsometricProjection.charts {Z M : Type} [MetricSpace Z] [TopologicalSpace M]
    {p : Z → M} (h : IsometricProjection p) {bd : Set M}
    (chart : ∀ c, LocalChart (p ⁻¹' bd) c) :
    letI := h.metric
    ∀ x, LocalChart bd x := by
  intro x
  obtain ⟨c, rfl⟩ := h.onto x
  exact h.chart (chart c)

end CFMP7.Descent

