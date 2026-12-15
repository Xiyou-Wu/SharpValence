import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-! R1 §7. A surjective, open, locally injective projection with transitive
isometric fibers admits a compatible base metric. No properness, cocompactness,
or preexisting metric on the base is needed. -/

namespace CFMP7.Descent
open Metric

variable {Z M : Type*} [MetricSpace Z] [TopologicalSpace M]

/-- These hypotheses follow from a universal covering by an isometric deck
action, but do not require a separate group data type. -/
structure IsometricProjection (p : Z → M) : Prop where
  onto : Function.Surjective p
  cont : Continuous p
  op : IsOpenMap p
  loc : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ Set.InjOn p U
  move : ∀ x x' y, p x = p x' → ∃ y', p y' = p y ∧ dist x' y' = dist x y

namespace IsometricProjection

variable {p : Z → M} (h : IsometricProjection p)

def lifts (p : Z → M) (x y : M) : Set ℝ :=
  {r | ∃ u v, p u = x ∧ p v = y ∧ dist u v = r}

noncomputable def baseDist (p : Z → M) (x y : M) := sInf (lifts p x y)

omit [TopologicalSpace M] in
theorem le_dist (p : Z → M) (u v : Z) : baseDist p (p u) (p v) ≤ dist u v := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, v, rfl, rfl, rfl⟩
  rintro r ⟨a, b, _, _, rfl⟩
  exact dist_nonneg

include h

theorem inhabited_lifts (x y : M) : (lifts p x y).Nonempty := by
  obtain ⟨u, rfl⟩ := h.onto x
  obtain ⟨v, rfl⟩ := h.onto y
  exact ⟨dist u v, u, v, rfl, rfl, rfl⟩

theorem lower {x y : M} {r : ℝ} (hb : ∀ u v, p u = x → p v = y → r ≤ dist u v) :
    r ≤ baseDist p x y := by
  refine le_csInf (h.inhabited_lifts x y) ?_
  rintro _ ⟨a, b, ha, hb', rfl⟩
  exact hb a b ha hb'

theorem self (x : M) : baseDist p x x = 0 := by
  obtain ⟨u, rfl⟩ := h.onto x
  exact le_antisymm ((le_dist p u u).trans_eq (dist_self u))
    (h.lower fun _ _ _ _ => dist_nonneg)

theorem comm (x y : M) : baseDist p x y = baseDist p y x := by
  suffices ∀ a b, baseDist p a b ≤ baseDist p b a from le_antisymm (this x y) (this y x)
  intro a b
  apply h.lower
  rintro u v rfl rfl
  exact (le_dist p v u).trans_eq (dist_comm _ _)

theorem triangle (x y z : M) :
    baseDist p x z ≤ baseDist p x y + baseDist p y z := by
  apply sub_le_iff_le_add.mp
  apply h.lower
  rintro u v rfl rfl
  rw [sub_le_iff_le_add, add_comm]
  apply sub_le_iff_le_add.mp
  apply h.lower
  rintro v' w hv' rfl
  obtain ⟨w', hw', hd⟩ := h.move v' v w hv'
  rw [← hw', ← hd, sub_le_iff_le_add]
  exact (le_dist p u w').trans ((dist_triangle u v w').trans_eq (add_comm _ _))

/-- The submetry property, with the lift of the center prescribed. -/
theorem lift_lt (u : Z) {y : M} {r : ℝ} (hr : baseDist p (p u) y < r) :
    ∃ v, p v = y ∧ dist u v < r := by
  obtain ⟨_, ⟨u', v, hu', hv, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (h.inhabited_lifts (p u) y) hr
  obtain ⟨w, hw, hd⟩ := h.move u' u v hu'
  exact ⟨w, hw.trans hv, hd.trans_lt hlt⟩

theorem small_ball (c : Z) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ ball c r, ∀ v ∈ ball c r,
      baseDist p (p u) (p v) = dist u v := by
  obtain ⟨U, hU, hc, hin⟩ := h.loc c
  obtain ⟨R, hR, hRU⟩ := isOpen_iff.mp hU c hc
  refine ⟨R / 3, by linarith, ?_⟩
  intro u hu v hv
  change dist u c < R / 3 at hu
  change dist v c < R / 3 at hv
  refine le_antisymm (le_dist p u v) (le_of_not_gt fun hlt => ?_)
  obtain ⟨w, hw, hdist⟩ := h.lift_lt u hlt
  have hwc : dist w c < R := by
    linarith [dist_triangle w u c, dist_triangle u c v, dist_comm w u, dist_comm c v]
  have hwv : w = v := hin (hRU hwc) (hRU (show dist v c < R by linarith)) hw
  exact (lt_irrefl _ (hwv ▸ hdist : dist u v < dist u v))

theorem separated (x y : M) (he : baseDist p x y = 0) : x = y := by
  obtain ⟨u, rfl⟩ := h.onto x
  obtain ⟨r, hr, hloc⟩ := h.small_ball u
  obtain ⟨v, rfl, huv⟩ := h.lift_lt u (he.trans_lt hr)
  rw [hloc u (mem_ball_self hr) v (by rw [mem_ball, dist_comm]; exact huv)] at he
  exact congrArg p (eq_of_dist_eq_zero he)

theorem topology (s : Set M) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ∀ y, baseDist p x y < r → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨u, rfl⟩ := h.onto x
    obtain ⟨r, hr, sub⟩ := isOpen_iff.mp (hs.preimage h.cont) u hx
    refine ⟨r, hr, fun y hy => ?_⟩
    obtain ⟨v, rfl, huv⟩ := h.lift_lt u hy
    exact sub (show v ∈ ball u r by rw [mem_ball, dist_comm]; exact huv)
  · intro hs
    have H : IsOpen (p ⁻¹' s) := by
      apply isOpen_iff.mpr
      intro u hu
      obtain ⟨r, hr, sub⟩ := hs (p u) hu
      refine ⟨r, hr, ?_⟩
      intro v hv
      apply sub
      exact lt_of_le_of_lt (le_dist p u v) (by rw [dist_comm]; exact hv)
    simpa only [Set.image_preimage_eq _ h.onto] using h.op _ H

/-- This metric induces the original base topology by definition. -/
noncomputable def metric (h : IsometricProjection p) : MetricSpace M :=
  MetricSpace.ofDistTopology (baseDist p) h.self h.comm h.triangle h.topology h.separated

theorem local_isometry :
    letI := h.metric
    ∀ c : Z, ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, r ≤ R →
      p '' ball c r = ball (p c) r ∧
      ∀ u ∈ ball c r, ∀ v ∈ ball c r, dist (p u) (p v) = dist u v := by
  letI := h.metric
  intro c
  obtain ⟨R, hR, hl⟩ := h.small_ball c
  refine ⟨R, hR, fun r hr => ⟨?_, fun u hu v hv =>
    hl u (ball_subset_ball hr hu) v (ball_subset_ball hr hv)⟩⟩
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact lt_of_le_of_lt (le_dist p v c) hv
  · intro hy
    rw [mem_ball, dist_comm] at hy
    obtain ⟨v, hv, hd⟩ := h.lift_lt c hy
    exact ⟨v, by rw [mem_ball, dist_comm]; exact hd, hv⟩

end IsometricProjection
end CFMP7.Descent


