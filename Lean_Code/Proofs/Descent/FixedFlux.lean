import Lean_Code.Proofs.Descent.Divergence
import Lean_Code.Proofs.Global.FixedRegion

/-! The fixed-domain contribution to the first variation is the sum of
eight explicit face integrals, including the moving cuts. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization MeasureTheory

variable (A : Realization.Gram) (M : Mat)

theorem image_cont (k : Idx) : Continuous (fun p => image M p k) :=
  continuous_finset_sum Finset.univ (fun j _ => (continuous_const (y := M k j)).mul
    ((continuous_apply j).comp point_cont))

theorem total_cont : Continuous (fun p => total (image M p)) :=
  continuous_finset_sum _ (fun i _ => image_cont M i)

theorem projected_cont (i : Fin 3) : Continuous (fun p => projected M p i) :=
  (image_cont M _).sub (((continuous_apply _).comp point_cont).mul (total_cont M))

theorem field_cont : ContinuousOn (field A M) (region A) :=
  continuousOn_pi.mpr fun i => (density_cont A).mul (projected_cont M i).continuousOn

theorem fieldD_cont : ContinuousOn (fieldD A M) (region A) := by
  have hp (k : Idx) : Continuous (fun p => point p k) := (continuous_apply k).comp point_cont
  have hrow (k : Idx) : Continuous (fun p => row A (point p) k) :=
    continuous_finset_sum _ (fun j _ => (hp j).mul continuous_const)
  have hq : Continuous (q A) :=
    (continuous_finset_sum _ (fun k _ => (hp k).mul (hrow k))).neg
  apply continuousOn_pi.mpr
  intro i
  have hd : Continuous (fun p => projectedD M p i) :=
    (continuous_const.sub (total_cont M)).sub ((hp _).mul continuous_const)
  have hn : Continuous (fun p => form A (dir i) (point p)) :=
    continuous_finset_sum _ (fun k _ => continuous_const.mul (hrow k))
  exact (density_cont A).mul (hd.continuousOn.add
    ((continuousOn_const.div hq.continuousOn (fun p h => (q_pos A h).ne')).mul
      ((projected_cont M i).mul hn).continuousOn))

theorem grad_projected (b : Vec) (p : Param) :
    (∑ i, grad b i * projected M p i) = b ⬝ᵥ image M p - level b p * total (image M p) := by
  simp [grad,projected,level,dotProduct,total,Fin.sum_univ_succ,point]
  ring

theorem grad_field (b : Vec) {p : Param} (h : level b p = 0) :
    (∑ i, grad b i * field A M p i) = density A p * (b ⬝ᵥ image M p) := by
  simp only [field, mul_left_comm (grad b _) (density A p),← Finset.mul_sum,
    grad_projected,h,zero_mul,sub_zero]

theorem integral_congr {b : Vec} {j : Fin 3} (hj : grad b j ≠ 0) {f g : Param → ℝ}
    (h : ∀ p ∈ region A, level b p = 0 → f p = g p) :
    integral A b j f = integral A b j g := by
  unfold integral
  exact congrArg (· / |grad b j|) (setIntegral_congr_fun (compact_graph A b j).measurableSet
    fun y hy => h _ hy (level_graph hj y))

theorem field_integral (k : Wall → Fin 3) (hk : ∀ w, grad (normal A w) (k w) ≠ 0) :
    (∫ p in region A, ∑ i, fieldD A M p i) =
      ∑ w, integral A (normal A w) (k w)
        (fun p => density A p * (normal A w ⬝ᵥ image M p)) := by
  rw [divergence A k hk (field_cont A M) (fieldD_cont A M) (fun _ hp => field_deriv A M hp)]
  exact Finset.sum_congr rfl fun w _ =>
    integral_congr A (hk w) fun _ _ h => grad_field A M _ h

theorem fixed_flux (hA : Ordinary A) (B : ℝ → Mat) (b : Mat) (t : ℝ)
    (ha : B t = Matrix.of A.g)
    (hd : ∀ i j, HasDerivAt (fun z => B z i j) (b i j) t)
    (hc : ∀ i j, ContDiffAt ℝ 1 (fun z => B z i j) t)
    (k : Wall → Fin 3) (hk : ∀ w, grad (normal A w) (k w) ≠ 0) :
    HasDerivAt (fun z => ∫ p in region A, raw (B z) p)
      (∑ w, integral A (normal A w) (k w)
        (fun p => density A p * (normal A w ⬝ᵥ image (velocity A b) p))) t := by
  rw [← field_integral A _ k hk]
  exact fixed_variation A hA B b t ha hd hc

end CFMPA.Density.Flux
