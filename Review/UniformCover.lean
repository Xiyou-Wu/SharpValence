import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! Uniformity over a neighbourhood of each target point suffices
for an onto covering, even without a global lower bound on radii. -/
noncomputable section
namespace CFMPA.Development
open Filter Topology Set Metric
open scoped Classical

theorem uniform_cover {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [ConnectedSpace Y] (q : X → Y)
    (h : ∀ y : Y, ∃ s : ℝ, 0<s ∧ ∀ x : X, dist (q x) y < s →
      Set.BijOn q (Metric.ball x s) (Metric.ball (q x) s) ∧
      ∀ u ∈ Metric.ball x s, ∀ v ∈ Metric.ball x s, dist (q u) (q v) = dist u v) :
    IsCoveringMap q ∧ Function.Surjective q := by
  have openq : IsOpenMap q := by
    intro W hW
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hx)
    obtain ⟨s,hs,H⟩ := h (q x)
    obtain ⟨b,e⟩ := H x (by rwa [dist_self])
    apply mem_of_superset (ball_mem_nhds _ (lt_min hs hr))
    intro y hy
    rw [mem_ball,lt_min_iff] at hy
    obtain ⟨z,hz,rfl⟩ := b.surjOn (show y ∈ ball (q x) s from hy.1)
    exact ⟨z,hrW ((e z hz x (mem_ball_self hs)).symm.trans_lt hy.2),rfl⟩
  have cont : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨s,hs,H⟩ := h (q x)
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨min s ε,lt_min hs hε,fun {z} hz => ?_⟩
    have e := (H x (by rwa [dist_self])).2
    exact (e z (lt_min_iff.mp hz).1 x (mem_ball_self hs)).trans_lt (lt_min_iff.mp hz).2
  have cl : IsClosed (range q) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨s,hs,H⟩ := h y
    filter_upwards [ball_mem_nhds y hs] with z hz
    rintro ⟨x,rfl⟩
    obtain ⟨u,_,hu⟩ := (H x hz).1.surjOn (show y ∈ ball (q x) s by
      rw [mem_ball,dist_comm]; exact hz)
    exact hy ⟨u,hu⟩
  have onto := range_eq_univ.mp
    ((show IsClopen (range q) from ⟨cl,openq.isOpen_range⟩).eq_univ (range_nonempty q))
  refine ⟨?_,onto⟩
  intro y
  obtain ⟨s,hs,H⟩ := h y
  have hr : 0 < s/3 := by linarith
  let F := {t : X // q t = y}
  let U (i : F) := ball i.val (s/3)
  letI : TopologicalSpace F := ⊥
  letI : DiscreteTopology F := ⟨rfl⟩
  obtain ⟨w,hw⟩ := onto y
  letI : Nonempty F := ⟨⟨w,hw⟩⟩
  letI : Nonempty (Y → X) := ⟨fun _ => w⟩
  have hi (i : F) : InjOn q (U i) :=
    (H i.val (by rw [i.property,dist_self];exact hs)).1.injOn.mono
      (ball_subset_ball (by linarith))
  have ht (x : X) (hx : dist (q x) y < s) :
      SurjOn q (ball x (s/3)) (ball (q x) (s/3)) := by
    intro z hz
    obtain ⟨b,e⟩ := H x hx
    obtain ⟨u,hu,rfl⟩ := b.surjOn (ball_subset_ball (show s/3 ≤ s by linarith) hz)
    exact ⟨u,(e u hu x (mem_ball_self hs)).symm.trans_lt hz,rfl⟩
  have hs' (i : F) : SurjOn q (U i) (ball y (s/3)) := by
    rw [← i.property]
    exact ht i.val (by rw [i.property,dist_self];exact hs)
  have he (i : F) {W : Set Y} (hW : W ⊆ ball y (s/3)) :
      IsOpen W ↔ IsOpen (q ⁻¹' W ∩ U i) := by
    refine ⟨fun a => (a.preimage cont).inter isOpen_ball,fun a => ?_⟩
    have ee : q '' (q ⁻¹' W ∩ U i) = W := by
      ext z
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu.1
      · intro hz
        obtain ⟨u,hu,rfl⟩ := hs' i (hW hz)
        exact ⟨u,⟨hz,hu⟩,rfl⟩
    rw [← ee]
    exact openq _ a
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j hne
    refine disjoint_left.mpr fun t hi' hj' => hne (Subtype.ext ?_)
    change dist t i.val < s/3 at hi'
    change dist t j.val < s/3 at hj'
    have hji : j.val ∈ ball i.val s := by
      rw [mem_ball]
      linarith [dist_triangle j.val t i.val,dist_comm j.val t]
    exact (H i.val (by rw [i.property,dist_self];exact hs)).1.injOn
      (mem_ball_self hs) hji (i.property.trans j.property.symm)
  have hu : q ⁻¹' ball y (s/3) ⊆ ⋃ i, U i := by
    intro t ht'
    change dist (q t) y < s/3 at ht'
    obtain ⟨k,hk,hb⟩ := ht t (by linarith)
      (show y ∈ ball (q t) (s/3) by rw [mem_ball,dist_comm];exact ht')
    exact mem_iUnion.mpr ⟨⟨k,hb⟩,mem_ball_comm.mp hk⟩
  let tr := IsOpen.trivializationDiscrete U (ball y (s/3)) isOpen_ball he hi hs' hd hu
  exact (IsEvenlyCovered.of_trivialization (t := tr)
    (show y ∈ ball y (s/3) from mem_ball_self hr)).to_isEvenlyCovered_preimage
end CFMPA.Development
