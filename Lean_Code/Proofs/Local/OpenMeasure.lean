import Lean_Code.Proofs.Local.Interiors

/-! R2 Lemma 7.2. Positive area of every open target set is forced
by the area charts on a surjective projection. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Set Topology Filter MeasureTheory
variable {Y G : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    {μ : Measure Y} {p : ℝ × ℝ → Y}

theorem projection_positive_of_onto (hp : IsLocalHomeomorphOn p {z | 0 < z.2})
    (onto : ∀ y, ∃ z, 0 < z.2 ∧ p z = y)
    (hm : ∀ z, 0 < z.2 → ∃ U ∈ 𝓝 z, Chart μ p U) : μ.IsOpenPosMeasure := by
  constructor
  intro V hV hv
  obtain ⟨y,hy⟩ := hv
  obtain ⟨z,hz,rfl⟩ := onto y
  obtain ⟨U,hu,h⟩ := hm z hz
  have he : p ⁻¹' V ∈ 𝓝 z := hp.continuousAt hz (hV.mem_nhds hy)
  obtain ⟨B,hb,ho,hz'⟩ := mem_nhds_iff.mp (inter_mem hu he)
  have hc := (h.2 B (hb.trans inter_subset_left) ho.measurableSet).2
  have hpos : hyperbolic B ≠ 0 := by
    have hh : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (density z)) := by unfold density; fun_prop
    rw [ne_eq,hyperbolic,withDensity_apply_eq_zero hh]
    apply (Measure.measure_pos_of_mem_nhds volume (x := z) _).ne'
    apply inter_mem _ (ho.mem_nhds hz')
    have hw : {z : ℝ × ℝ | 0 < z.2} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds hz
    filter_upwards [hw] with x hx
    have hh : 0 < x.2 := hx
    exact (ENNReal.ofReal_pos.mpr (show 0 < density x by unfold density; positivity)).ne'
  exact ne_of_gt ((hc.symm ▸ hpos.bot_lt : 0 < μ (p '' B)).trans_le
    (measure_mono (image_subset_iff.mpr (hb.trans inter_subset_right))))

theorem projection_positive {u : G → Triangle} {l : Y → G} {γ : G → (ℝ × ℝ) → Y}
    (hp : IsLocalHomeomorphOn p {z | 0 < z.2})
    (hc : FaceCharts p u id l γ)
    (hm : LocalProjection μ p {z | 0 < z.2}) : μ.IsOpenPosMeasure := by
  refine projection_positive_of_onto hp ?_ ?_
  · intro y
    obtain ⟨g,z,hz,rfl⟩ := hc.cover y
    exact ⟨z,(u g).positive hz,(hc.lift g z hz).symm⟩
  intro z hz
  obtain ⟨U,ho,hu,h⟩ := hm z hz
  exact ⟨U,ho.mem_nhds hu,h⟩

end CFMPA.Sharp
