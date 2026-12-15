import Lean_Code.Proofs.Volume.InteriorAngles

/-! R2 Lemma 7.2. A local area preserving projection need not be
one-to-one on the triangle. Compact induction on chart neighborhoods
integrates the actual cardinality of each fiber. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory Filter Topology
open scoped Classical

def hyperbolic := volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (density p))

theorem real_hyperbolic (s : Set (ℝ × ℝ)) : hyperbolic.real s = area s := by
  rw [Measure.real_def,hyperbolic,withDensity_apply',area]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => by
    change 0 ≤ density p; unfold density; positivity)
    (show AEStronglyMeasurable density (volume.restrict s) from by
      unfold density; exact (by fun_prop : Measurable _).aestronglyMeasurable)).symm

theorem Triangle.compact (t : Triangle) : IsCompact t.points := by
  cases t with
  | left => exact band_compact _ _ _ _
  | right => exact band_compact _ _ _ _
  | proper =>
    rw [points,region]
    split <;> exact (band_compact _ _ _ _).union (band_compact _ _ _ _)

variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (p : ℝ × ℝ → Y)

def fiber (s : Set (ℝ × ℝ)) (y : Y) := s ∩ p ⁻¹' {y}
def count (s : Set (ℝ × ℝ)) (y : Y) : ℝ := ((fiber p s y).ncard:ℝ)

def Chart (u : Set (ℝ × ℝ)) :=
  InjOn p u ∧ ∀ s ⊆ u, MeasurableSet s →
    MeasurableSet (p '' s) ∧ μ (p '' s) = hyperbolic s

def LocalProjection (s : Set (ℝ × ℝ)) :=
  ∀ x ∈ s, ∃ u, IsOpen u ∧ x ∈ u ∧ Chart μ p u

variable [IsFiniteMeasure μ]

def CountLaw (s : Set (ℝ × ℝ)) :=
  (∀ y, (fiber p s y).Finite) ∧ hyperbolic s ≠ ⊤ ∧ Integrable (count p s) μ ∧
  (∫ y, count p s y ∂μ) = hyperbolic.real s

theorem chart_count {u s : Set (ℝ × ℝ)} (h : Chart μ p u) (hs : s ⊆ u) (hm : MeasurableSet s) :
    CountLaw μ p s := by
  have he (y) : (fiber p s y).Subsingleton :=
    fun a ha b hb => h.1 (hs ha.1) (hs hb.1)
      ((show p a = y from ha.2).trans (show p b = y from hb.2).symm)
  obtain ⟨hv,hh⟩ := h.2 s hs hm
  have hh' : count p s = (p '' s).indicator 1 := by
    funext y
    rw [count]
    by_cases hy : y ∈ p '' s
    · obtain ⟨x,hx,hxy⟩ := hy
      have ha := (he y).eq_singleton_of_mem (show x ∈ fiber p s y from ⟨hx,hxy⟩)
      rw [ha,ncard_singleton,indicator_of_mem (show y ∈ p '' s from ⟨x,hx,hxy⟩)]
      simp
    · have ha : fiber p s y = ∅ := eq_empty_of_forall_notMem
        (fun x hx => hy ⟨x,hx.1,hx.2⟩)
      rw [ha,ncard_empty,indicator_of_notMem hy]
      simp
  refine ⟨fun y => (he y).finite,hh ▸ measure_ne_top μ (p '' s),?_,?_⟩
  · rw [hh']
    exact (integrable_indicator_iff hv).mpr (integrable_const _)
  rw [hh',integral_indicator_one hv,Measure.real_def,Measure.real_def,hh]

omit [IsFiniteMeasure μ] in
theorem union_count {s t : Set (ℝ × ℝ)} (hs : CountLaw μ p s) (ht : CountLaw μ p t)
    (hd : Disjoint s t) (hm : MeasurableSet t) : CountLaw μ p (s ∪ t) := by
  have hu (y) : fiber p (s ∪ t) y = fiber p s y ∪ fiber p t y := union_inter_distrib_right _ _ _
  have he : count p (s ∪ t) = fun y => count p s y + count p t y := by
    funext y
    rw [count,hu,ncard_union_eq (s:=fiber p s y) (t:=fiber p t y) (hd.mono inter_subset_left inter_subset_left) (hs.1 y) (ht.1 y),
      Nat.cast_add]
    rfl
  refine ⟨fun y => (hu y).symm ▸ (hs.1 y).union (ht.1 y),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hs.2.1,ht.2.1⟩) (measure_union_le _ _),?_,?_⟩
  · rw [he]; exact hs.2.2.1.add ht.2.2.1
  rw [he,integral_add hs.2.2.1 ht.2.2.1,hs.2.2.2,ht.2.2.2,measureReal_union hd hm hs.2.1 ht.2.1]

def Good (s : Set (ℝ × ℝ)) := ∃ u, s ⊆ u ∧ IsOpen u ∧
    ∀ t ⊆ u, MeasurableSet t → CountLaw μ p t

theorem compact_count {s : Set (ℝ × ℝ)} (hc : IsCompact s) (hp : LocalProjection μ p s) :
    CountLaw μ p s := by
  have h : Good μ p s := by
    refine hc.induction_on ?_ ?_ ?_ ?_
    · refine ⟨∅,Subset.rfl,isOpen_empty,fun t ht _ => ?_⟩
      rw [subset_empty_iff.mp ht]
      simp [CountLaw,count,fiber]
      rw [show count p ∅ = 0 by ext; simp [count,fiber]]; exact integrable_zero Y ℝ μ
    · rintro a b ha ⟨u,hb,ho,hu⟩
      exact ⟨u,ha.trans hb,ho,hu⟩
    · rintro a b ⟨u,ha,ho,hu⟩ ⟨v,hb,hp,hv⟩
      refine ⟨u ∪ v,union_subset_union ha hb,ho.union hp,fun t ht hm => ?_⟩
      have he : t = t \ v ∪ t ∩ v := by ext; simp
      rw [he]
      exact union_count μ p (hu _ (by grind) (hm.diff hp.measurableSet))
        (hv _ inter_subset_right (hm.inter hp.measurableSet)) (by grind) (hm.inter hp.measurableSet)
    · intro x hx
      obtain ⟨u,ho,hu,hc⟩ := hp x hx
      exact ⟨u,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu),
        u,Subset.rfl,ho,fun _ ht hm => chart_count μ p hc ht hm⟩
  obtain ⟨u,hu,_,hh⟩ := h
  exact hh _ hu hc.measurableSet

theorem Triangle.positive (t : Triangle) {z : ℝ × ℝ} (hz : z ∈ t.points) : 0 < z.2 := by
  have H (A B : Vertex) (h : A.x < B.x) : (A.link B).Covers A.x B.x :=
    Arc.covers_of_endpoints (by simpa using A.pos) (by rw [A.right _ h]; exact B.pos)
  cases t with
  | left A B C e _ r => exact ((H A C (e.trans_lt r)) _ hz.1).trans_le hz.2.1
  | right A B C _ _ r => exact ((H A B r) _ hz.1).trans_le hz.2.1
  | proper A B C ab bc _ =>
    rw [points,region] at hz
    split at hz
    · rcases hz with h|h
      · exact (H A B ab _ h.1).trans_le h.2.1
      · exact (H B C bc _ h.1).trans_le h.2.1
    rcases hz with h|h
    · exact (H A C (ab.trans bc) z.1 ⟨h.1.1,h.1.2.trans bc.le⟩).trans_le h.2.1
    · exact (H A C (ab.trans bc) z.1 ⟨ab.le.trans h.1.1,h.1.2⟩).trans_le h.2.1

theorem integral_fiber (t : Triangle) (h : LocalProjection μ p t.points) :
    Integrable (count p t.points) μ ∧ (∫ y, count p t.points y ∂μ) = area t.points := by
  have H := compact_count μ p t.compact h
  exact ⟨H.2.2.1,H.2.2.2.trans (real_hyperbolic _)⟩

end CFMPA.HalfPlane
