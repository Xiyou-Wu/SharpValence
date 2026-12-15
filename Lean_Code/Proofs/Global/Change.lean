import Lean_Code.Proofs.Global.Jacobi

/-! Interior part of Schläfli variation. The full derivative of the 
hyperbolic volume also has contributions from moving truncation planes. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization Real

def quad (B : Mat) (x : Vec) : ℝ := x ⬝ᵥ B.mulVec x

def raw (B : Mat) (p : Param) := √(-B.det) / (-quad B (point p))^2

def velocity (A : Realization.Gram) (b : Mat) : Mat :=
  (1/2 : ℝ) • ((Matrix.of A.g)⁻¹ * b)

theorem form_matrix (A : Realization.Gram) (x y : Vec) :
    form A x y = x ⬝ᵥ (Matrix.of A.g).mulVec y := by
  simp only [form,row,dotProduct,Matrix.mulVec,Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z => x i * z) ?_
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem raw_eq (A : Realization.Gram) (p : Param) : raw (Matrix.of A.g) p = density A p := by
  rw [raw,density,Frame.gram_det,neg_neg,q,form_matrix]; rfl

theorem velocity_eval (A : Realization.Gram) (hA : Ordinary A) (b : Mat) (p : Param) :
    form A (image (velocity A b) p) (point p) = (1/2:ℝ) * quad b (point p) := by
  have hu : IsUnit (Matrix.of A.g).det := by
    rw [Frame.gram_det,isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (show 0 < Frame.Δ (Frame.slots A) from hA).ne'
  rw [form_symm,form_matrix,image,velocity,Matrix.smul_mulVec,
    Matrix.mulVec_smul,Matrix.mulVec_mulVec,← mul_assoc,Matrix.mul_nonsing_inv _ hu,one_mul,
    dotProduct_smul,smul_eq_mul]
  rfl

theorem quad_deriv (B : ℝ → Mat) (b : Mat) (t : ℝ)
    (hd : ∀ i j, HasDerivAt (fun z => B z i j) (b i j) t) (x : Vec) :
    HasDerivAt (fun z => quad (B z) x) (quad b x) t := by
  simp only [quad,Matrix.mulVec,dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum
    fun j _ => (hd i j).mul_const (x j)).const_mul (x i)

private theorem deriv_density (d q : ℝ → ℝ) (t r a : ℝ)
    (hd : HasDerivAt d (d t * r) t) (hq : HasDerivAt q (-a) t)
    (hdp : 0 < d t) (hqp : 0 < q t) :
    HasDerivAt (fun u => √(d u) / (q u)^2)
      (√(d t) / (q t)^2 * ((1/2)*r + 4*((1/2)*a)/(q t))) t := by
  convert (hd.sqrt hdp.ne').fun_div (hq.pow 2) (by exact (sq_pos_of_pos hqp).ne') using 1
  simp only [Pi.pow_apply]
  have hs := Real.sqrt_pos.mpr hdp
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hdp.le]
  ring

theorem density_deriv (A : Realization.Gram) (hA : Ordinary A) (B : ℝ → Mat) (b : Mat)
    (t : ℝ) (ha : B t = Matrix.of A.g)
    (hd : ∀ i j, HasDerivAt (fun z => B z i j) (b i j) t)
    {p : Param} (hp : p ∈ region A) :
    HasDerivAt (fun z => raw (B z) p) (∑ i, fieldD A (velocity A b) p i) t := by
  have hdet : 0 < -(B t).det := by rw [ha,Frame.gram_det,neg_neg]; exact hA
  have hu : IsUnit (B t).det := isUnit_iff_ne_zero.mpr (neg_ne_zero.mp hdet.ne')
  have hq : 0 < -quad (B t) (point p) := by
    rw [ha,quad,← form_matrix]
    exact q_pos A hp
  have hd' : HasDerivAt (fun z => -(B z).det) (-(B t).det * ((B t)⁻¹ * b).trace) t := by
    rw [neg_mul]
    exact (det_deriv B b t hu hd).neg
  have h := deriv_density (fun z => -(B z).det) (fun z => -quad (B z) (point p)) t
    _ _ hd' (quad_deriv B b t hd (point p)).neg hdet hq
  rw [divergence A _ hp,velocity_eval A hA,← raw_eq,← ha]
  simp only [ha] at h ⊢
  simp only [velocity,Matrix.trace_smul,smul_eq_mul,raw,quad,← form_matrix,q] at h ⊢
  exact h

end CFMPA.Density
