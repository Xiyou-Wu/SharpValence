import Lean_Code.Proofs.Volume.AreaLift
import Lean_Code.Proofs.Sharp.Subdivide

/-! R2 Lemma 7.2. Gauss–Bonnet for a target with a finite geodesic
triangulation, using a local area preserving projection and a.e. one
sheet. Signed integral formula for a second family on the same target. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory

variable {Y G V : Type} [MeasurableSpace Y] [Fintype G] [Fintype V]
  (μ : Measure Y) [IsFiniteMeasure μ] (p : ℝ × ℝ → Y)

theorem gauss_bonnet (t : G → Triangle) (v : Sharp.Dart G → V) (χY : ℤ)
    (hy : 2*χY = 2*(Fintype.card V : ℤ) - Fintype.card G)
    (ht : ∀ y, Sharp.atVertex v (fun j => (t j.1).angle j.2) y = 2*π)
    (h : ∀ g, LocalProjection μ p (t g).points)
    (hm : ∀ᵐ y ∂μ, ∑ g, count p (t g).points y = 1) :
    μ.real univ = -2 * π * χY := by
  have H := integral_congr_ae hm
  rw [integral_finset_sum _ (fun g _ => (integral_fiber μ p (t g) (h g)).1),integral_const,
    smul_eq_mul,mul_one] at H
  rw [← H,← Sharp.total_defect v (fun j => (t j.1).angle j.2) χY hy ht]
  exact Finset.sum_congr rfl fun g _ =>
    (integral_fiber μ p (t g) (h g)).2.trans (t g).defect

theorem signed_degree (t : G → Triangle) (d χY : ℤ) (η : G → ℝ)
    (h : ∀ g, LocalProjection μ p (t g).points)
    (hm : ∀ᵐ y ∂μ, ∑ g, η g * count p (t g).points y = d)
    (hY : μ.real univ = -2 * π * χY) :
    ∑ g, η g * area (t g).points = -2 * π * d * χY := by
  exact Sharp.degree_integral μ d χY η _ (fun g y => (fiber p (t g).points y).ncard)
    hm (fun g => (integral_fiber μ p (t g) (h g)).1)
    (fun g => (integral_fiber μ p (t g) (h g)).2) hY

end CFMPA.HalfPlane
