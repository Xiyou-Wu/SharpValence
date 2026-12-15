import Lean_Code.Proofs.Volume.InteriorAngles

/-! R2 Lemma 7.2. Nullity of the sides of each lifted triangle,
including both vertical-side cases. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory

private theorem null_graph {g : ℝ → ℝ} (hg : Continuous g) :
    volume {p : ℝ × ℝ | p.2 = g p.1} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 = g p.1} := (isClosed_eq (continuous_snd (X := ℝ)) (hg.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have h (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = g p.1} = {g x} := rfl
  simp [h]

private theorem null_vertical (a : ℝ) : volume {p : ℝ × ℝ | p.1 = a} = 0 := by
  rw [show {p : ℝ × ℝ | p.1 = a} = ({a} : Set ℝ) ×ˢ (univ : Set ℝ) by ext; simp]
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  simp

private theorem frontier_cap {s t : Set (ℝ × ℝ)} (hs : volume (frontier s) = 0)
    (ht : volume (frontier t) = 0) : volume (frontier (s ∩ t)) = 0 :=
  measure_mono_null (frontier_inter_subset s t) (measure_union_null
    (measure_mono_null inter_subset_left hs) (measure_mono_null inter_subset_right ht))

private theorem frontier_cup {s t : Set (ℝ × ℝ)} (hs : volume (frontier s) = 0)
    (ht : volume (frontier t) = 0) : volume (frontier (s ∪ t)) = 0 :=
  measure_mono_null (frontier_union_subset s t) (measure_union_null
    (measure_mono_null inter_subset_left hs) (measure_mono_null inter_subset_right ht))

theorem band_boundary (a b : ℝ) (g h : Arc) : volume (frontier (band a b g h)) = 0 := by
  change volume (frontier (({p : ℝ × ℝ | a ≤ p.1} ∩ {p | p.1 ≤ b}) ∩
    ({p | g.height p.1 ≤ p.2} ∩ {p | p.2 ≤ h.height p.1}))) = 0
  refine frontier_cap (frontier_cap ?_ ?_) (frontier_cap ?_ ?_)
  · exact measure_mono_null (frontier_le_subset_eq continuous_const continuous_fst)
      (by simpa only [eq_comm] using null_vertical a)
  · exact measure_mono_null (frontier_le_subset_eq continuous_fst continuous_const) (null_vertical b)
  · exact measure_mono_null
      (frontier_le_subset_eq (g.height_cont.comp continuous_fst) continuous_snd)
      (by simpa only [eq_comm] using null_graph g.height_cont)
  · exact measure_mono_null
      (frontier_le_subset_eq continuous_snd (h.height_cont.comp continuous_fst))
      (null_graph h.height_cont)

theorem triangle_boundary (t : Triangle) : volume (frontier t.points) = 0 := by
  cases t with
  | left => exact band_boundary _ _ _ _
  | right => exact band_boundary _ _ _ _
  | proper =>
    rw [Triangle.points,region]
    split <;> exact frontier_cup (band_boundary _ _ _ _) (band_boundary _ _ _ _)

end CFMPA.Sharp
