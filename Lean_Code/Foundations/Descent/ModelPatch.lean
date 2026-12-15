import Lean_Code.Foundations.Descent.GlueMetric
import Lean_Code.Foundations.Assembly.Atlas

noncomputable section
namespace CFMP7.Descent.Patch
open Set Filter Spec Metric Real
open scoped Topology
variable {X I : Type} [TopologicalSpace X]

def Models (p : Patch X) (bd : Set X) : Prop :=
  ∃ (R : ℝ) (φ : X → V4), 0 < R ∧ φ p.center = ![1,0,0,0] ∧
    BijOn φ p.U (modelBall (p.center ∈ bd) R) ∧
    (∀ y ∈ p.U, y ∈ bd ↔ p.center ∈ bd ∧ φ y 3 = 0) ∧
    ∀ y ∈ p.U, ∀ z ∈ p.U, cosh (p.d y z) = -lorentz (φ y) (φ z)

theorem shrink {p : Patch X} {bd : Set X} (h : p.Models bd)
    (m : MetricSpace X) (ht : metricTopology m = (inferInstance : TopologicalSpace X))
    (W : Set X) (ho : IsOpen W) (hw : p.center ∈ W)
    (agree : ∀ u ∈ W, ∀ v ∈ W, (letI := m; dist u v) = p.d u v) :
    letI := m
    LocalChart bd p.center := by
  obtain ⟨R,φ,hR,hφ,hbij,hbd,hd⟩ := h
  have hn : W ∩ p.U ∈ 𝓝 p.center := inter_mem (ho.mem_nhds hw)
    (mem_of_superset (p.small _ p.inside 1 zero_lt_one) fun _ hh => hh.1)
  obtain ⟨a,ha,hA⟩ := p.base _ p.inside _ hn
  have h0 (y) (hy : y ∈ p.U) : cosh (p.d y p.center) = φ y 0 := by
    rw [hd _ hy _ p.inside,hφ]
    simp [lorentz]
  have hN : W ∩ p.U ∈ @nhds X (metricTopology m) p.center := by rw [ht]; exact hn
  letI := m
  obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.mp hN
  let r := min R (min a b)
  have hr : 0 < r := lt_min hR (lt_min ha hb)
  have sub : ball p.center r ⊆ W ∩ p.U :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hB
  refine ⟨r,φ,hr,hφ,⟨?_,hbij.2.1.mono (sub.trans inter_subset_right),?_⟩,
    fun y hy => hbd y (sub hy).2,fun y hy z hz => ?_⟩
  · intro y hy
    obtain ⟨u,v,_,w⟩ := hbij.1 (sub hy).2
    have H := (cosh_lt dist_nonneg hr.le).mpr (show dist y p.center < r from hy)
    rw [agree _ (sub hy).1 _ hw,h0 _ (sub hy).2] at H
    exact ⟨u,v,H,w⟩
  · rintro z ⟨hu,hz,hl,hb'⟩
    have hle : cosh r ≤ cosh R := le_of_not_gt fun h =>
      (min_le_left R (min a b)).not_gt ((cosh_lt hR.le hr.le).mp h)
    obtain ⟨y,hy,rfl⟩ := hbij.2.2 (show z ∈ modelBall _ R from ⟨hu,hz,hl.trans_le hle,hb'⟩)
    rw [← h0 y hy] at hl
    have hh := (cosh_lt (p.nonneg _ hy _ p.inside) hr.le).mp hl
    have hy' := (hA _ hy (by rw [p.symm _ p.inside _ hy]; exact hh.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1
    exact ⟨y, by rw [mem_ball,agree _ hy' _ hw]; exact hh,rfl⟩
  · rw [agree _ (sub hy).1 _ (sub hz).1, hd _ (sub hy).2 _ (sub hz).2]



open Realization
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}

def Piecewise (c : Compatible P G) (p : I → Patch (Glued c)) : Prop :=
  ∀ t (x : Piece (G t)), ∃ (i : I) (U : Set (Piece (G t))), IsOpen U ∧ x ∈ U ∧
    point c t x ∈ (p i).U ∧
    ∀ y ∈ U, ∀ z ∈ U, cosh ((p i).d (point c t y) (point c t z)) =
      distCosh (G t) y.val z.val

private theorem finish {Y : Type} [MetricSpace Y] [CompactSpace Y] {bd : Set Y}
    (h : ∀ x, LocalChart bd x) : CompleteSpace Y ∧ FiniteVolume Y ∧ ∀ x, LocalChart bd x :=
  ⟨inferInstance,finite_volume h,h⟩

theorem atlas [Fintype T] [Nonempty T] (c : Compatible P G)
    (p : I → Patch (Glued c)) (a : Agree p)
    (all : ∀ x, ∃ i, (p i).center = x)
    (models : ∀ i, (p i).Models (boundary c)) (pieces : Piecewise c p) : Atlas c := by
  letI : CompactSpace (Glued c) := glued_compact c
  let t := Classical.arbitrary T
  letI : Nonempty (Glued c) := ⟨point c t
    ⟨corner _ 0 1,(corner_mem _ (by decide : (0 : Idx) ≠ 1)).1⟩⟩
  obtain ⟨m,ht,H⟩ := glue p a all
  have HC : letI := m; ∀ x, LocalChart (boundary c) x := by
    intro x
    obtain ⟨i,rfl⟩ := all x
    obtain ⟨W,ho,hw,ha⟩ := H i _ (p i).inside
    exact shrink (models i) m ht W ho hw ha
  refine ⟨m,ht,?_,?_⟩
  · intro t x
    obtain ⟨i,U,ho,hx,hx',hd⟩ := pieces t x
    obtain ⟨W,hw,hw',ha⟩ := H i _ hx'
    have cc : Continuous (point c t) := continuous_quot_mk.comp continuous_sigmaMk
    refine ⟨U ∩ (point c t ⁻¹' W),ho.inter (hw.preimage cc),⟨hx,hw'⟩,?_⟩
    intro y hy z hz
    rw [ha _ hy.2 _ hz.2]
    exact hd y hy.1 z hz.1
  · have hc : @CompactSpace (Glued c) (metricTopology m) := by rw [ht]; infer_instance
    exact @finish _ m hc _ HC

end CFMP7.Descent.Patch
