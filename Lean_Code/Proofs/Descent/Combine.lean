import Lean_Code.Proofs.Descent.FixedFlux
import Lean_Code.Proofs.Hessian.Flux
import Lean_Code.Proofs.Global.Shell

/-! Combine the transport field and the signed motion of each cut. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian CFMPA.Global MeasureTheory Real
open scoped Classical Matrix

theorem level_dot (r : Vec) (p : Param) : level r p = r ⬝ᵥ point p := by
  rw [dotProduct_comm]
  rfl

theorem face_sum (A : Realization.Gram) (b : Vec) (i : Fin 3)
    {f g : Param → ℝ} (hf : ContinuousOn f (region A)) (hg : ContinuousOn g (region A)) :
    integral A b i f + integral A b i g = integral A b i (fun p => f p + g p) := by
  unfold integral
  rw [← add_div,integral_add (on_graph A i hf b) (on_graph A i hg b)]

theorem combine_flux (x : Six) (hx : x ∈ domain) (v : Six) :
    let A := shape x hx.1
    let D := gramD x v
    (∑ w, integral A (normal A w) (pivot w)
      (fun p => density A p * (normal A w ⬝ᵥ image (velocity A D) p))) +
    (∑ k, integral A (A.g k) (coordinate k) (fun p => -(density A p * level (D k) p))) =
    (∑ w : Wall, integral A (normal A w) (pivot w)
      (fun p => density A p * form A (u A D w) (point p))) := by
  let A := shape x hx.1
  let D := gramD x v
  let h (w : Wall) (p : Param) := -(density A p * level (normalD D w) p)
  have he : (∑ k, integral A (A.g k) (coordinate k) (fun p => -(density A p * level (D k) p))) =
      ∑ w, integral A (normal A w) (pivot w) (h w) := by
    rw [Fintype.sum_sum_type]
    have hz (k : Idx) : integral A (normal A (.inl k)) (pivot (.inl k)) (h (.inl k)) = 0 := by
      simp [integral,h,normalD,level]
    simp only [hz,Finset.sum_const_zero,zero_add]
    rfl
  dsimp only
  rw [he,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have cf : Continuous (fun p => normal A w ⬝ᵥ image (velocity A D) p) :=
    continuous_finset_sum _ (fun j _ => (continuous_const (y := normal A w j)).mul
      (image_cont _ j))
  have ch : ContinuousOn (h w) (region A) :=
    ((density_cont A).mul (level_cont (normalD D w)).continuousOn).neg
  refine (face_sum A (normal A w) (pivot w) ((density_cont A).mul cf.continuousOn) ch).trans ?_
  apply integral_congr A (pivot_ok A w)
  intro p _ hp
  have H := u_form x hx v w (point p) (by rwa [← level_dot])
  change density A p * (normal A w ⬝ᵥ image (velocity A D) p) + h w p =
    density A p * form A (u A D w) (point p)
  dsimp only at H
  rw [H]
  simp only [h,level_dot,z,sub_dotProduct,Matrix.dotProduct_mulVec,image,A,D]
  ring

end CFMPA.Density.Flux
