import Lean_Code.Foundations.Descent.LogFlux
import Lean_Code.Foundations.Annulus.PlaneIntegral

/-! R2. Compute the logarithmic area of a circular annulus tiled by
countably many disks up to a null set. -/
namespace CFMP7.Descent.LogDisk
open Real Set MeasureTheory Metric Annulus
noncomputable section

variable {I : Type} {L M : ℝ} {c d : I → ℂ} {r s : I → ℝ}

structure Carpet (L : ℝ) (c : I → ℂ) (r : I → ℝ) : Prop where
  pos : 0 < L
  radii : ∀ i, 0 < r i
  off : ∀ i, r i < ‖c i‖
  inside : ∀ i, ball (c i) (r i) ⊆ openBand L
  apart : Pairwise (fun i j => Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
  full : volume (openBand L \ ⋃ i, ball (c i) (r i)) = 0

def ratio (c : I → ℂ) (r : I → ℝ) (i : I) := r i / ‖c i‖

theorem Carpet.good (hc : Carpet L c r) (i : I) : Good (ratio c r i) :=
  ⟨div_pos (hc.radii i) ((hc.radii i).trans (hc.off i)),
    (div_lt_one ((hc.radii i).trans (hc.off i))).mpr (hc.off i)⟩

theorem Carpet.integral (hc : Carpet L c r) (i : I) :
    (∫ z in ball (c i) (r i), density z) = 2*π*area (ratio c r i) := by
  rw [← diskIntegral_eq (hc.radii i) (hc.off i)]
  unfold diskIntegral
  rw [disk_area (hc.radii i).le (hc.off i)]
  unfold area ratio
  rw [← width_B (hc.radii i).le (hc.off i)]
  ring


theorem Carpet.sum [Countable I] (hc : Carpet L c r) :
    HasSum (fun i => area (ratio c r i)) L := by
  let A := ⋃ i, ball (c i) (r i)
  have he : A =ᵐ[volume] openBand L := by
    have hu : A ⊆ openBand L := iUnion_subset hc.inside
    have hh : ∀ᵐ z ∂volume, z ∉ openBand L \ A := by
      rw [ae_iff]
      simpa only [not_not] using hc.full
    filter_upwards [hh] with z hz
    exact propext ⟨fun h => hu h,fun h => by_contra fun hh => hz ⟨h,hh⟩⟩
  have hi : IntegrableOn density A := (integrable_band L).mono_set (iUnion_subset hc.inside)
  have hs := hasSum_integral_iUnion (fun _ => measurableSet_ball) hc.apart hi
  rw [setIntegral_congr_set he,integral_band hc.pos] at hs
  have hh := hs.mul_left (2*π)⁻¹
  simpa only [hc.integral,inv_mul_cancel_left₀ two_pi_pos.ne'] using hh

theorem Carpet.rigid [Countable I] (hc : Carpet L c r) (hd : Carpet M d s)
    {u v : I → ℝ → ℝ}
    (h : ∀ i, Image (ratio c r i) (ratio d s i) (u i) (v i))
    (hf : HasSum (fun i => flux (ratio c r i) (u i) (v i)) (2*π*(M-L))) :
    M = L := equal_height h hc.sum hd.sum hf

end
end CFMP7.Descent.LogDisk
