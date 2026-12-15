import Lean_Code.Foundations.Annulus.PlaneIntegral

/-! R1 §4. Integrate the nonnegative density over the disjoint union of
open disks, allowing equality on the two walls and between closures. -/
namespace CFMP7.Annulus
open Real MeasureTheory Set Metric
noncomputable section

theorem ball_subset_band {H : ℝ} {c : ℂ} {r : ℝ}
    (hb : 1 ≤ ‖c‖ - r ∧ ‖c‖ + r ≤ exp H) : ball c r ⊆ openBand H := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have he := abs_le.mp (abs_norm_sub_norm_le z c)
  constructor <;> linarith [hb.1, hb.2]

theorem plane_packing {V : Type} {S : Finset V} {H : ℝ} {c : V → ℂ} {r : V → ℝ}
    (hH : 0 < H) (hr : ∀ i ∈ S, 0 < r i)
    (hb : ∀ i ∈ S, 1 ≤ ‖c i‖ - r i ∧ ‖c i‖ + r i ≤ exp H)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (ball (c i) (r i)) (ball (c j) (r j))) :
    ∑ i ∈ S, diskIntegral (c i) (r i) ≤ 2*π*H := by
  let D := fun i => ball (c i) (r i)
  have he (i) (hi : i ∈ S) : D i ⊆ openBand H := ball_subset_band (hb i hi)
  have hu : (⋃ i ∈ S, D i) ⊆ openBand H := iUnion₂_subset he
  have hi := integrable_band H
  calc
    _ = ∑ i ∈ S, ∫ z in D i, density z := by
      exact Finset.sum_congr rfl fun i h => diskIntegral_eq (hr i h) (by linarith [(hb i h).1])
    _ = ∫ z in ⋃ i ∈ S, D i, density z :=
      (integral_biUnion_finset S (s := D) (fun _ _ => measurableSet_ball)
        (fun i h j k => hd i h j k) (fun i h => hi.mono_set (he i h))).symm
    _ ≤ ∫ z in openBand H, density z :=
      setIntegral_mono_set hi (Filter.Eventually.of_forall fun z => inv_nonneg.mpr (sq_nonneg ‖z‖))
        (Filter.Eventually.of_forall fun _ h => hu h)
    _ = _ := integral_band hH

end
end CFMP7.Annulus
