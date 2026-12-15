import Lean_Code.Proofs.Hessian.North

/-! Transforming the octahedral density along the north-pole rays. -/
noncomputable section
namespace CFMPA.Oct
open CFMPA.Density Set MeasureTheory Real

private def matrixN (p : Param) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p 2*(1+p 1)/2, p 2*p 0/2, p 0*(1+p 1)/2;
     p 2*(1-p 1)/2,-p 2*p 0/2, p 0*(1-p 1)/2;
     0,0,-1]

private def mapN (p : Param) := (matrixN p).toLin'.toContinuousLinearMap

private theorem detN (p : Param) : (mapN p).det = (p 2)^2*p 0/2 := by
  change LinearMap.det (matrixN p).toLin' = _
  rw [LinearMap.det_toLin',Matrix.det_fin_three]
  simp [matrixN]; ring

private theorem derN (p : Param) (_ : p ∈ northSet) :
    HasFDerivWithinAt north (mapN p) northSet p := by
  have hf : DifferentiableAt ℝ north p := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [north] <;> fun_prop
  suffices fderiv ℝ north p = mapN p by rw [← this]; exact hf.hasFDerivAt.hasFDerivWithinAt
  ext v i
  have hd : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)
  have he := hasDerivAt_pi.mp (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)) i
  apply he.unique
  have h := hasDerivAt_pi.mp hd
  change HasDerivAt (fun t : ℝ => north (p + t • v) i) ((matrixN p).toLin' v i) 0
  fin_cases i
  · convert (((h 2).mul (h 0)).mul ((h 1).const_add 1)).div_const 2 using 1
    simp [Matrix.toLin'_apply,dotProduct,matrixN,Fin.sum_univ_succ]; ring
  · convert (((h 2).mul (h 0)).mul ((h 1).const_sub 1)).div_const 2 using 1
    simp [Matrix.toLin'_apply,dotProduct,matrixN,Fin.sum_univ_succ]; ring
  · convert (h 2).const_sub 1 using 1
    simp [Matrix.toLin'_apply,dotProduct,matrixN,Fin.sum_univ_succ]

def radial (u t s : ℝ) : ℝ := u/2 / (2-s*(1+u^2*(1+t^2)/2))^2
def ray (p : Param) : ℝ := radial (p 0) (p 1) (p 2)

private theorem push_density (p : Param) (hp : p ∈ northSet) :
    |(mapN p).det| • rho (north p) = ray p := by
  have hu := hp.1.1
  have hs := hp.2.2.1
  rw [detN,abs_of_pos (by positivity),smul_eq_mul,rho,
    show 1 - (north p 0 ^ 2 + north p 1 ^ 2 + north p 2 ^ 2) =
      p 2 * (2-p 2*(1+p 0^2*(1+p 1^2)/2)) by simp [north]; ring,
    mul_pow,ray,radial]
  field_simp

theorem ray_int : IntegrableOn ray northSet := by
  have hi : IntegrableOn rho quadrant := rho_integrable.mono_set (fun _ h => h.2.2)
  rw [← north_image,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    MeasureTheory.volume (f' := mapN) north_meas derN north_inj] at hi
  exact hi.congr (ae_restrict_of_forall_mem north_meas push_density)

theorem v8_ray : v8 = 4 * ∫ p in northSet, ray p := by
  rw [v8_quadrant,← north_image,integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume (f' := mapN) north_meas derN north_inj]
  exact congrArg (fun x : ℝ => 4*x) (setIntegral_congr_fun north_meas push_density)

end CFMPA.Oct
