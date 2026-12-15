import Mathlib.Analysis.Calculus.Deriv.Prod
import Lean_Code.Foundations.Geometry.FaceFrame
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Hyperbolic metric density on the actual CFMP7 projective block. The
first row of the lifted frame is the point on the unit hyperboloid, the
other rows are derivatives of its normalized affine coordinates. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization Set Real MeasureTheory
abbrev Param := Fin 3 → ℝ

def point (p : Param) : Vec := ![1 - p 0 - p 1 - p 2,p 0,p 1,p 2]

def dir (i : Fin 3) : Vec := ![![-1,1,0,0],![-1,0,1,0],![-1,0,0,1]] i

def region (A : Realization.Gram) := {p : Param | Block A (point p)}

theorem point_cont : Continuous point := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [point] <;> fun_prop

theorem point_total (p : Param) : ∑ i, point p i = 1 := by
  simp [point, Fin.sum_univ_succ]; ring

theorem region_compact (A : Realization.Gram) : IsCompact (region A) := by
  let proj := fun x : Vec => ![x 1, x 2, x 3]
  have hc : Continuous proj := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [proj] <;> fun_prop
  rw [show region A = proj '' {x | Block A x} by
    ext p
    constructor
    · intro h
      exact ⟨point p,h,by ext i; fin_cases i <;> rfl⟩
    · rintro ⟨x,hx,rfl⟩
      change Block A (point (proj x))
      suffices h : point (proj x) = x by rw [h]; exact hx
      have ht := hx.total
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] at ht
      ext i
      fin_cases i
      · change 1 - x 1 - x 2 - x 3 = x 0
        change x 0 + (x 1 + (x 2 + (x 3 + 0))) = 1 at ht
        linarith
      all_goals rfl]
  exact (compact_block A).image hc

variable (A : Realization.Gram)
def q (p : Param) := -form A (point p) (point p)
def t (p : Param) (i : Fin 3) := form A (dir i) (point p) / q A p
def tangent (p : Param) (i : Fin 3) : Vec :=
  scale (√(q A p))⁻¹ (dir i + t A p i • point p)

def metric (p : Param) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => form A (tangent A p i) (tangent A p j))

def frame (p : Param) (a : Param) : Matrix Idx Idx ℝ :=
  Matrix.of ![point p, dir 0 + a 0 • point p, dir 1 + a 1 • point p, dir 2 + a 2 • point p]

set_option maxHeartbeats 800000 in
theorem frame_det (p a : Param) : (frame p a).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, frame, dir, point,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

def liftFrame (p : Param) := (√(q A p))⁻¹ • frame p (t A p)

theorem lift_zero (p : Param) : liftFrame A p 0 = normalize A (point p) := rfl
theorem lift_succ (p : Param) (i : Fin 3) : liftFrame A p i.succ = tangent A p i := by
  fin_cases i <;> rfl

theorem q_pos {p : Param} (hp : p ∈ region A) : 0 < q A p := neg_pos.mpr (timelike hp)

theorem lift_orthogonal {p : Param} (hp : p ∈ region A) (i : Fin 3) :
    form A (liftFrame A p 0) (liftFrame A p i.succ) = 0 := by
  rw [form_symm,lift_zero,lift_succ,tangent,Realization.normalize,form_scale]
  have h (u : ℝ) : form A (dir i + u • point p) (point p) =
      form A (dir i) (point p) + u * form A (point p) (point p) := by
    simp [form,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [h,t,show form A (point p) (point p) = -q A p from (neg_neg _).symm,
    mul_neg,div_mul_cancel₀ _ (q_pos A hp).ne',add_neg_cancel,mul_zero]

def pairMat (p : Param) := liftFrame A p * Matrix.of A.g * (liftFrame A p).transpose

theorem pairMat_apply (p : Param) (i j : Idx) :
    pairMat A p i j = form A (liftFrame A p i) (liftFrame A p j) := by
  simp only [pairMat,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    form,row, Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem metric_det {p : Param} (hp : p ∈ region A) :
    (metric A p).det = Frame.Δ (Frame.slots A) / q A p ^ 4 := by
  have he : (pairMat A p).det = -(metric A p).det := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    have hm : (pairMat A p).submatrix Fin.succ Fin.succ = metric A p := by
      ext i j
      simp [Matrix.submatrix_apply,pairMat_apply,lift_succ,metric]
    have h0 : pairMat A p 0 0 = -1 := by rw [pairMat_apply,lift_zero]; exact normalized_unit hp
    have hz (i : Fin 3) : pairMat A p 0 i.succ = 0 := by rw [pairMat_apply]; exact lift_orthogonal A hp i
    simp [hm,h0,hz]
  rw [pairMat,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    Frame.gram_det,liftFrame,Matrix.det_smul,frame_det,Fintype.card_fin] at he
  have h : (√(q A p))⁻¹ ^ 4 = (q A p ^ 2)⁻¹ := by
    rw [inv_pow, show (4 : ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt (q_pos A hp).le]
  rw [h] at he
  rw [← neg_inj,← he]
  ring

theorem point_line (p : Param) (i : Fin 3) (z : ℝ) :
    point (p + z • (Pi.single i 1 : Param)) = point p + z • dir i := by
  ext j
  fin_cases i <;> fin_cases j <;> simp +decide [point,dir] <;> ring

theorem form_line (x v : Vec) :
    HasDerivAt (fun z : ℝ => form A (x + z • v) (x + z • v)) (2 * form A v x) 0 := by
  have hc (i : Idx) : HasDerivAt (fun z : ℝ => (x + z • v) i) (v i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
  have hr (i : Idx) : HasDerivAt (fun z : ℝ => row A (x + z • v) i) (row A v i) 0 :=
    HasDerivAt.fun_sum fun j _ => (hc j).mul_const (A.g i j)
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hc i).fun_mul (hr i)
  simp only [zero_smul,add_zero,Finset.sum_add_distrib] at he
  rw [two_mul, ← form_symm A x v] 
  convert he using 1
  change form A x v + form A x v = form A v x + form A x v
  rw [form_symm A v x]

theorem tangent_deriv {p : Param} (hp : p ∈ region A) (i : Fin 3) :
    HasDerivAt (fun z : ℝ => Realization.normalize A (point (p + z • (Pi.single i 1 : Param))))
      (tangent A p i) 0 := by
  have hq := q_pos A hp
  have hs : 0 < √(q A p) := sqrt_pos.mpr hq
  let f := fun z : ℝ => -form A (point p + z • dir i) (point p + z • dir i)
  have hf : HasDerivAt f (-(2 * form A (dir i) (point p))) 0 :=
    (form_line A _ _).neg
  have hf0 : f 0 = q A p := by simp [f,q]
  have h := (hf.sqrt (hf0.trans_ne hq.ne')).inv (by rw [hf0]; exact hs.ne')
  rw [hf0] at h
  simp only [point_line]
  apply hasDerivAt_pi.mpr
  intro j
  have he : HasDerivAt (fun z : ℝ => (point p + z • dir i) j) (dir i j) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (dir i j)).const_add (point p j))
  convert h.fun_mul he using 1
  simp only [tangent,t,scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.inv_apply,
    hf0,zero_smul,Pi.zero_apply,add_zero,Real.sq_sqrt hq.le]
  field_simp
  ring

theorem metric_lorentz (h : Ordinary A) (p : Param) (i j : Fin 3) :
    metric A p i j = Spec.lorentz (Frame.coords (Frame.slots A) (tangent A p i))
      (Frame.coords (Frame.slots A) (tangent A p j)) :=
  (Frame.coords_form h _ _).symm

def density (p : Param) := √(Frame.Δ (Frame.slots A)) / q A p ^ 2
def volume (A : Realization.Gram) := ∫ p in region A, density A p

theorem density_eq {p : Param} (hp : p ∈ region A) :
    density A p = √((metric A p).det) := by
  rw [metric_det A hp,Real.sqrt_div' _ (by positivity),show q A p ^ 4 = (q A p ^ 2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]
  rfl

theorem density_pos (h : Ordinary A) {p : Param} (hp : p ∈ region A) :
    0 < density A p := by
  have hd : 0 < Frame.Δ (Frame.slots A) := h
  exact div_pos (sqrt_pos.mpr hd) (sq_pos_of_pos (q_pos A hp))

theorem density_cont : ContinuousOn (density A) (region A) := by
  have hp (i : Idx) : Continuous (fun p => point p i) := (continuous_apply i).comp point_cont
  have hq : Continuous (q A) := by
    unfold q form row
    exact (continuous_finset_sum _ (fun i _ => (hp i).mul
      (continuous_finset_sum _ fun j _ => (hp j).mul continuous_const))).neg
  exact continuousOn_const.div (hq.pow 2).continuousOn
    (fun p hp => (sq_pos_of_pos (q_pos A hp)).ne')

theorem density_integrable : IntegrableOn (density A) (region A) :=
  (density_cont A).integrableOn_compact (region_compact A)

end CFMPA.Density
