import Lean_Code.Proofs.Hessian.Scalar
import Lean_Code.Proofs.Hessian.Nonsingular

/-! R2 §8: the analytic germ in the six squared edge lengths, and the
first-order Taylor polynomial with a uniform quadratic remainder. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell
open scoped ContDiff

def D (y : Six) := Gram.delta (C (y 0)) (C (y 1)) (C (y 2)) (C (y 3)) (C (y 4)) (C (y 5))
def R (i j : Fin 6) (y : Six) := Gram.face (C (y 0)) (C (y i)) (C (y j))
def T (y : Six) := √(D y / (R 1 3 y * R 2 4 y))
def S (y : Six) := U (y 0) * T y
def ratio (y : Six) := S y * V (y 0 * S y ^ 2)
def linear (y : Six) := -(y 0)/24 + (y 5 - (y 1 + y 2 + y 3 + y 4))/8

@[simp] theorem D_zero : D 0 = 16 := by norm_num [D, Gram.delta]
@[simp] theorem R_zero (i j) : R i j 0 = 4 := by norm_num [R, Gram.face]
@[simp] theorem T_zero : T 0 = 1 := by norm_num [T]
@[simp] theorem S_zero : S 0 = 1 := by simp [S]
@[simp] theorem ratio_zero : ratio 0 = 1 := by simp [ratio]

private theorem coord_smooth (i : Fin 6) :
    ContDiffAt ℝ ω (fun y : Six => C (y i)) 0 :=
  (show ContDiffAt ℝ ω C ((0 : Six) i) from C_analytic.contDiffAt).comp
    (f := fun y : Six => y i) 0 (by fun_prop)

set_option maxHeartbeats 1000000 in
theorem D_smooth : ContDiffAt ℝ ω D 0 := by
  have h0 := coord_smooth 0
  have h1 := coord_smooth 1
  have h2 := coord_smooth 2
  have h3 := coord_smooth 3
  have h4 := coord_smooth 4
  have h5 := coord_smooth 5
  unfold D Gram.delta
  fun_prop

theorem R_smooth (i j : Fin 6) : ContDiffAt ℝ ω (R i j) 0 := by
  have h0 := coord_smooth 0
  have hi := coord_smooth i
  have hj := coord_smooth j
  unfold R Gram.face
  fun_prop

theorem T_smooth : ContDiffAt ℝ ω T 0 :=
  (D_smooth.div ((R_smooth 1 3).mul (R_smooth 2 4)) (by norm_num)).sqrt (by norm_num)

theorem S_smooth : ContDiffAt ℝ ω S 0 :=
  ((show ContDiffAt ℝ ω U ((0 : Six) 0) from U_analytic.contDiffAt).comp
    (f := fun y : Six => y 0) 0 (by fun_prop)).mul T_smooth

theorem ratio_analytic : AnalyticAt ℝ ratio 0 := by
  have hv : ContDiffAt ℝ ω V ((0 : Six) 0 * S 0 ^ 2) := by
    simpa using (V_analytic.contDiffAt (n := ω))
  exact (S_smooth.mul (hv.comp (f := fun y : Six => y 0 * S y^2) 0
    ((show ContDiffAt ℝ ω (fun y : Six => y 0) 0 by fun_prop).mul (S_smooth.pow 2)))).analyticAt

private theorem cr (v : Six) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => C ((t • v) i)) (v i / 2) 0 := by
  have hh := (hasDerivAt_id' (0 : ℝ)).mul_const (v i)
  convert C_deriv.comp_of_eq 0 hh (by simp) using 1
  ring

private theorem R_deriv (v : Six) (i j : Fin 6) :
    HasDerivAt (fun t : ℝ => R i j (t • v)) (2 * (v 0 + v i + v j)) 0 := by
  have a := cr v 0
  have b := cr v i
  have d := cr v j
  convert (((((a.pow 2).sub_const 1).add (b.pow 2)).add (d.pow 2)).add
    (((a.const_mul 2).mul b).mul d)) using 1
  norm_num
  ring

set_option maxHeartbeats 1200000 in
theorem D_deriv (v : Six) :
    HasDerivAt (fun t : ℝ => D (t • v))
      (4 * (v 0 + v 1 + v 2 + v 3 + v 4 + v 5)) 0 := by
  have a := cr v 0
  have b := cr v 1
  have c := cr v 2
  have d := cr v 3
  have e := cr v 4
  have f := cr v 5
  have h₁ := ((((((a.pow 2).add (b.pow 2)).add (c.pow 2)).add (d.pow 2)).add
    (e.pow 2)).add (f.pow 2)).sub_const 1
  have h₂ := (((((a.mul b).mul d).add ((a.mul c).mul e)).add ((b.mul c).mul f)).add
    ((d.mul e).mul f)).const_mul 2
  have h₃ := (((((a.mul c).mul d).mul f).add (((a.mul b).mul e).mul f)).add
    (((b.mul c).mul d).mul e)).const_mul 2
  have h₄ := (((a.pow 2).mul (f.pow 2)).add ((b.pow 2).mul (e.pow 2))).add
    ((c.pow 2).mul (d.pow 2))
  convert (((h₁.add h₂).add h₃).sub h₄) using 1
  norm_num
  ring

theorem T_deriv (v : Six) :
    HasDerivAt (fun t : ℝ => T (t • v))
      ((v 5 - (v 1 + v 2 + v 3 + v 4) - 3*v 0)/8) 0 := by
  have h := (D_deriv v).fun_div ((R_deriv v 1 3).mul (R_deriv v 2 4)) (by norm_num)
  convert h.sqrt (by norm_num) using 1
  norm_num
  ring

private theorem S_deriv (v : Six) :
    HasDerivAt (fun t : ℝ => S (t • v)) (linear v - v 0/6) 0 := by
  have h := U_deriv.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)) (by simp)
  convert h.mul (T_deriv v) using 1
  norm_num [linear]
  ring

theorem ratio_deriv (v : Six) :
    HasDerivAt (fun t : ℝ => ratio (t • v)) (linear v) 0 := by
  have h := V_deriv.comp_of_eq 0
    (((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).mul ((S_deriv v).pow 2)) (by simp)
  convert (S_deriv v).mul h using 1
  norm_num
  ring

theorem ratio_fderiv (v : Six) : fderiv ℝ ratio 0 v = linear v := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 :=
    by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  exact (ratio_analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv
    (by simp)).unique (ratio_deriv v)

theorem ratio_taylor :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y : Six in 𝓝 0, |ratio y - (1 + linear y)| ≤ B * ‖y‖^2 := by
  obtain ⟨p,hp⟩ := ratio_analytic
  obtain ⟨B,hB,h⟩ := (hp.isBigO_sub_partialSum_pow 2).exists_pos
  refine ⟨B,hB,?_⟩
  filter_upwards [h.bound] with y hy
  have he : p.partialSum 2 y = 1 + linear y := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, ratio_zero, ← ratio_fderiv, hp.fderiv_eq]
    rfl
  simpa [he, Real.norm_eq_abs] using hy

end CFMPA.Hessian
