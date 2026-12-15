import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! CFMP(7), R1 §5. Selected polynomial identities from CFMP8.Gram. All six arguments are in the order 01, 02, 03, 12, 13, 23. -/
noncomputable section
namespace CFMP7.Gram

def face (a b d : ℝ) : ℝ := a ^ 2 - 1 + b ^ 2 + d ^ 2 + 2 * a * b * d

def delta (a b c d e f : ℝ) : ℝ :=
  a^2 + b^2 + c^2 + d^2 + e^2 + f^2 - 1
  + 2*(a*b*d + a*c*e + b*c*f + d*e*f)
  + 2*(a*c*d*f + a*b*e*f + b*c*d*e)
  - (a^2*f^2 + b^2*e^2 + c^2*d^2)

def num (a b c d e f : ℝ) : ℝ := b*c + d*e + a*(b*e+c*d) - (a^2-1)*f

def angle (a b c d e f : ℝ) : ℝ :=
  Real.arccos (num a b c d e f / Real.sqrt (face a b d * face a c e))

theorem gram (a b c d e f : ℝ) :
    face a b d * face a c e - (num a b c d e f)^2 =
      (a^2-1)*delta a b c d e f := by
  unfold face num delta
  ring

theorem axial (a f : ℝ) :
    delta a 1 1 1 1 f = (a+1)*(f+1)*(4-(a-1)*(f-1)) := by
  unfold delta
  ring

private theorem pair_prod {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x*y :=
  one_le_mul_of_one_le_of_one_le hx hy

variable {a b c d e f : ℝ}
theorem face_pos (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) : 0 < face a b d := by
  unfold face
  linarith only [pair_prod ha ha, pair_prod hb hb, pair_prod hd hd,
    pair_prod (pair_prod ha hb) hd]

theorem angle_zero (b c d e f : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) : angle 1 b c d e f = 0 := by
  have h : 0 < (b+d)*(c+e) := mul_pos (by linarith) (by linarith)
  unfold angle
  rw [show face 1 b d * face 1 c e = ((b+d)*(c+e))^2 from by unfold face; ring,
    Real.sqrt_sq h.le, show num 1 b c d e f = (b+d)*(c+e) from by unfold num; ring,
    div_self h.ne', Real.arccos_one]

theorem angle_nonneg (a b c d e f : ℝ) : 0 ≤ angle a b c d e f :=
  Real.arccos_nonneg _

theorem angle_domain (ha : 1 < a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hΔ : 0 < delta a b c d e f) :
    num a b c d e f / Real.sqrt (face a b d * face a c e) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hq := mul_pos (face_pos ha.le hb hd) (face_pos ha.le hc he)
  have hr := Real.sqrt_pos.mpr hq
  have hs : 0 < a^2 - 1 := by nlinarith only [ha]
  have hu : (num a b c d e f)^2 < (Real.sqrt (face a b d * face a c e))^2 := by
    rw [Real.sq_sqrt hq.le]
    linarith only [gram a b c d e f, mul_pos hs hΔ]
  constructor
  · rw [lt_div_iff₀ hr]
    nlinarith only [hr, hu]
  · rw [div_lt_iff₀ hr]
    nlinarith only [hr, hu]

theorem angle_mem (ha : 1 < a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hΔ : 0 < delta a b c d e f) :
    angle a b c d e f ∈ Set.Ioo 0 Real.pi := by
  have hD := angle_domain ha hb hc hd he hΔ
  exact ⟨Real.arccos_pos.mpr hD.2, Real.arccos_lt_pi.mpr hD.1⟩

theorem cos_angle (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hΔ : 0 ≤ delta a b c d e f) :
    Real.cos (angle a b c d e f) =
      num a b c d e f / Real.sqrt (face a b d * face a c e) := by
  have hq := mul_pos (face_pos ha hb hd) (face_pos ha hc he)
  have hr := Real.sqrt_pos.mpr hq
  have hs : 0 ≤ a^2 - 1 := by nlinarith only [ha]
  have hu : (num a b c d e f)^2 ≤ (Real.sqrt (face a b d * face a c e))^2 := by
    rw [Real.sq_sqrt hq.le]
    linarith only [gram a b c d e f, mul_nonneg hs hΔ]
  apply Real.cos_arccos
  · rw [le_div_iff₀ hr]
    nlinarith only [hr, hu]
  · rw [div_le_iff₀ hr]
    nlinarith only [hr, hu]

/-- Equation (7) also holds when the distinguished edge is on the boundary. -/
theorem sin_angle (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hΔ : 0 ≤ delta a b c d e f) :
    Real.sin (angle a b c d e f) =
      Real.sqrt (a^2-1) * Real.sqrt (delta a b c d e f) /
        Real.sqrt (face a b d * face a c e) := by
  have hq := mul_pos (face_pos ha hb hd) (face_pos ha hc he)
  have hs : 0 ≤ a^2 - 1 := by nlinarith only [ha]
  unfold angle
  rw [Real.sin_arccos, div_pow, Real.sq_sqrt hq.le,
    ← div_self hq.ne', ← sub_div, gram, Real.sqrt_div (mul_nonneg hs hΔ),
    Real.sqrt_mul hs, div_self hq.ne']
theorem continuous_angle {X : Type*} [TopologicalSpace X]
    {A B C D E F : X → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) (hE : Continuous E) (hF : Continuous F)
    (ha : ∀ x, 1 ≤ A x) (hb : ∀ x, 1 ≤ B x) (hc : ∀ x, 1 ≤ C x)
    (hd : ∀ x, 1 ≤ D x) (he : ∀ x, 1 ≤ E x) :
    Continuous (fun x => angle (A x) (B x) (C x) (D x) (E x) (F x)) := by
  unfold angle
  apply Real.continuous_arccos.comp
  apply Continuous.div
  · unfold num
    fun_prop
  · unfold face
    fun_prop
  · intro x
    exact (Real.sqrt_pos.mpr (mul_pos (face_pos (ha x) (hb x) (hd x))
      (face_pos (ha x) (hc x) (he x)))).ne'


def matrix (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -a, -b, -c; -a, 1, -d, -e; -b, -d, 1, -f; -c, -e, -f, 1]

theorem matrix_det (a b c d e f : ℝ) :
    (matrix a b c d e f).det = -delta a b c d e f := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, matrix, Matrix.submatrix_apply,
    Fin.succAbove, delta]
  ring

theorem angle_swap_root (a b c d e f : ℝ) :
    angle a d e b c f = angle a b c d e f := by
  unfold angle
  rw [show face a d b = face a b d from by unfold face; ring,
    show face a e c = face a c e from by unfold face; ring,
    show num a d e b c f = num a b c d e f from by unfold num; ring]

theorem angle_swap_opp (a b c d e f : ℝ) :
    angle a c b e d f = angle a b c d e f := by
  unfold angle
  rw [mul_comm (face a c e),
    show num a c b e d f = num a b c d e f from by unfold num; ring]

end CFMP7.Gram

