import Lean_Code.Proofs.Global.MaxVolume
import Mathlib.MeasureTheory.Function.Jacobian

/-! A projective change of chart in barycentric coordinates.
The Jacobian uses the affine slice of the positive cone. -/
noncomputable section
namespace CFMPA.Density.Transport
open CFMP7 CFMP7.Realization Filter Topology MeasureTheory Real
open scoped Classical

def mass (M : Mat) (p : Param) := total (image M p)
def chart (M : Mat) (p : Param) : Param := fun j => image M p j.succ / mass M p

theorem chart_eq (M : Mat) (p : Param) (h : mass M p ≠ 0) :
    mass M p • point (chart M p) = image M p := by
  ext j
  induction j using Fin.cases with
  | zero =>
    change mass M p * (1-chart M p 0-chart M p 1-chart M p 2) = _
    simp only [chart,mul_sub,mul_one,mul_div_cancel₀ _ h]
    simp [mass,total,Fin.sum_univ_succ]
    ring
  | succ i =>
    rw [Pi.smul_apply,smul_eq_mul,Oct.point_succ]
    exact mul_div_cancel₀ _ h

theorem diff_chart (M : Mat) (p : Param) (h : mass M p ≠ 0) :
    DifferentiableAt ℝ (chart M) p := by
  have hp (i : Idx) : DifferentiableAt ℝ (fun x => point x i) p := by
    fin_cases i <;> simp [point] <;> fun_prop
  have hm (i : Idx) : DifferentiableAt ℝ (fun x => image M x i) p :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => (hp j).const_mul (M i j)
  have ht : DifferentiableAt ℝ (mass M) p := DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hm j
  apply differentiableAt_pi.mpr
  intro i
  simp only [chart,div_eq_mul_inv]
  exact (hm i.succ).mul (ht.inv h)

def differential (M : Mat) (p : Param) := fderiv ℝ (chart M) p

theorem derivative (M : Mat) (p : Param) (h : mass M p ≠ 0) (i j : Fin 3) :
    differential M p (Pi.single i 1) j =
    (M.mulVec (dir i) j.succ * mass M p -
      image M p j.succ * total (M.mulVec (dir i))) / mass M p ^ 2 := by
  let L := fun z : ℝ => p + z • (Pi.single i 1 : Param)
  have hc (k) : HasDerivAt (fun z => point (L z) k) (dir i k) 0 := by
    simp only [L,point_line]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (dir i k)).const_add (point p k))
  have hm (k) : HasDerivAt (fun z => image M (L z) k) (M.mulVec (dir i) k) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hc a).const_mul (M k a)
  have ht : HasDerivAt (fun z => mass M (L z)) (total (M.mulVec (dir i))) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hm k
  have hl : HasDerivAt L (Pi.single i 1) 0 := by
    simpa [L] using (((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i 1 : Param)).const_add p)
  have h0 : L 0 = p := by simp [L]
  have hd := ((ContinuousLinearMap.proj j : Param →L[ℝ] ℝ).hasFDerivAt.comp p
    (diff_chart M p h).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl h0.symm
  have hg := (hm j.succ).fun_div ht (by simpa only [h0] using h)
  rw [h0] at hg
  exact hd.unique hg

def lift (D : Param →L[ℝ] Param) : Mat :=
  Matrix.of (Fin.cons (Pi.single 0 1 : Vec) fun i : Fin 3 => Fin.cons 0 (D (Pi.single i 1)))

theorem lift_det (D : Param →L[ℝ] Param) : (lift D).det = D.det := by
  have hm : (lift D).submatrix Fin.succ Fin.succ = (LinearMap.toMatrix' D.toLinearMap).transpose := by
    ext i j
    simp [lift,LinearMap.toMatrix'_apply]
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have hz (i : Fin 3) : lift D 0 i.succ = 0 := by simp [lift]
  have ho : lift D 0 0 = 1 := by simp [lift]
  simp [hz,ho,hm,LinearMap.det_toMatrix']

theorem lift_eval (D : Param →L[ℝ] Param) (y : Param) (i : Fin 3) (k : Idx) :
    (lift D * frame y 0) i.succ k = ∑ j : Fin 3, D (Pi.single i 1) j * dir j k := by
  simp [lift,frame,Matrix.mul_apply,Fin.sum_univ_succ]

theorem lift_zero (D : Param →L[ℝ] Param) (y : Param) (k : Idx) :
    (lift D * frame y 0) 0 k = point y k := by
  simp [lift,frame,Matrix.mul_apply,Pi.single_apply]

theorem dir_eval (a : Param) (j : Fin 3) :
    (∑ i : Fin 3, a i * dir i j.succ) = a j := by
  fin_cases j <;> simp [Fin.sum_univ_succ,dir]

theorem dir_total (a : Param) :
    total (fun k => ∑ j : Fin 3, a j * dir j k) = 0 := by
  simp [total,Fin.sum_univ_succ,dir]
  ring

theorem vec_eq {a b : Vec} (h : total a = total b)
    (hs : ∀ i : Fin 3, a i.succ = b i.succ) : a = b := by
  ext i
  induction i using Fin.cases with
  | zero => simpa [total,Fin.sum_univ_succ,hs] using h
  | succ j => exact hs j

theorem dir_transform (M : Mat) (p : Param) (h : mass M p ≠ 0) (i : Fin 3) :
    M.mulVec (dir i) + (-total (M.mulVec (dir i)) / mass M p) • image M p =
    mass M p • (fun k => ∑ j : Fin 3, differential M p (Pi.single i 1) j * dir j k) := by
  apply vec_eq
  · have hs (r : ℝ) (v : Vec) : total (r • v) = r * total v := by
      simp [total,Finset.mul_sum]
    have ha (u v : Vec) : total (u + v) = total u + total v := by
      simp [total,Finset.sum_add_distrib]
    rw [ha,hs,hs,dir_total,← show mass M p = total (image M p) from rfl,div_mul_cancel₀ _ h]
    ring
  intro j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,dir_eval,derivative M p h]
  field_simp
  ring

theorem det_chart (M : Mat) (p : Param) (h : mass M p ≠ 0) :
    (differential M p).det = M.det / mass M p ^ 4 := by
  let a := fun i => -total (M.mulVec (dir i)) / mass M p
  have hm : frame p a * M.transpose =
      mass M p • (lift (differential M p) * frame (chart M p) 0) := by
    ext i k
    have he : (frame p a * M.transpose) i k = M.mulVec (frame p a i) k := congrFun (Matrix.vecMul_transpose M (frame p a i)) k
    rw [he,Matrix.smul_apply,smul_eq_mul]
    induction i using Fin.cases with
    | zero =>
      rw [lift_zero]
      exact (congrFun (chart_eq M p h) k).symm
    | succ i =>
      have he : frame p a i.succ = dir i + a i • point p := by fin_cases i <;> rfl
      rw [he,Matrix.mulVec_add,Matrix.mulVec_smul,lift_eval]
      exact congrFun (dir_transform M p h i) k
  have he := congrArg Matrix.det hm
  rw [Matrix.det_mul,frame_det,one_mul,Matrix.det_transpose,Matrix.det_smul,Matrix.det_mul,
    lift_det,frame_det,mul_one,Fintype.card_fin] at he
  rw [eq_div_iff (pow_ne_zero _ h),he,mul_comm]

end CFMPA.Density.Transport
