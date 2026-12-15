import Lean_Code.Proofs.Descent.PlaneDivergence
import Lean_Code.Proofs.PlaneField
import Lean_Code.Proofs.Hessian.Flux
import Lean_Code.Proofs.Volume.EdgeTerm

/-! Codimension-two formula for a tangential first-variation field on any
support plane. All integrals use the actual clipped face and its edges. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian CFMPA.Global MeasureTheory Real
open scoped Classical

variable (A : Realization.Gram)

theorem contract_Y (b : Vec) (i : Fin 3) (z : Vec) (d : Vec)
    (hi : grad b i ≠ 0) (hz : z ⬝ᵥ b = 0)
    (y : Slice) (hy : planeLevel b i d y = 0) :
    (∑ l, planeGrad b i d l * Y A b i z y l) = (d ⬝ᵥ z) * (1 / q A (graph b i y)) := by
  have E := plane_contraction b i z hi hz y d
  change level d (graph b i y) = 0 at hy
  rw [hy,mul_zero,sub_zero] at E
  simp only [Y,← mul_div_assoc,← Finset.sum_div]
  rw [dotProduct_comm d z,← E]
  simp only [planeGrad]
  rw [show (∑ l, (grad d (i.succAbove l) - grad d i / grad b i * grad b (i.succAbove l)) *
      numY i z y l) =
      (∑ l, numY i z y l * (grad d (i.succAbove l) - grad d i / grad b i *
        grad b (i.succAbove l))) from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem edge_flux (b : Vec) (i : Fin 3) (z d : Vec) (l : Fin 2)
    (hi : grad b i ≠ 0) (hz : z ⬝ᵥ b = 0) (hl : planeGrad b i d l ≠ 0) :
    edgeIntegral A b i d l (fun y => ∑ j, planeGrad b i d j * Y A b i z y j) =
      (d ⬝ᵥ z) * edgeIntegral A b i d l (fun y => 1/q A (graph b i y)) := by
  unfold edgeIntegral
  simp_rw [contract_Y A b i z d hi hz _ (edge_zero hl _)]
  rw [integral_const_mul,mul_div_assoc]

theorem face_flux (k : Wall → Fin 3) (w : Wall) (z : Vec)
    (hi : grad (normal A w) (k w) ≠ 0) (hz : normal A w ⬝ᵥ z = 0) :
    integral A (normal A w) (k w) (fun p => density A p * form A z (point p)) =
      ∑ v ∈ neighbors w, √(Frame.Δ (Frame.slots A)) / 2 *
        (normal A v ⬝ᵥ z) * edgeTerm A k w v := by
  let b := normal A w
  let i := k w
  have hu : z ⬝ᵥ b = 0 := (dotProduct_comm _ _).trans hz
  have H (y : Slice) :
      density A (graph b i y) * form A z (point (graph b i y)) =
        √(Frame.Δ (Frame.slots A)) / 2 * ∑ j, dY A b i z y j := by
    rw [sum_dY A b i z hi hu,density]
    ring
  change (∫ y in face A b i, density A (graph b i y) * form A z (point (graph b i y))) /
    |grad b i| = _
  simp_rw [H]
  rw [integral_const_mul,plane_divergence A w i hi (Y_cont A b i z) (dY_cont A b i z)
    (Y_deriv A b i z),Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v hv
  rw [edge_flux A b i z _ _ hi hu (edgePivot_ne hi hv)]
  unfold edgeTerm b i
  ring

theorem single_face (x : Six) (hx : x ∈ domain) (v : Six) (w : Wall) :
    let A := shape x hx.1
    let D := gramD x v
    integral A (normal A w) (pivot w) (fun p => density A p * form A (u A D w) (point p)) =
      ∑ t ∈ neighbors w, √(discr x) / 2 * (normal A t ⬝ᵥ u A D w) * edgeTerm A pivot w t := by
  have h := Hessian.gram_det x
  rw [lengthGram_shape x hx.1,Frame.gram_det,neg_inj] at h
  dsimp only
  rw [face_flux _ pivot w _ (pivot_ok _ w) (u_perp x hx v w),h]

end CFMPA.Density.Flux
