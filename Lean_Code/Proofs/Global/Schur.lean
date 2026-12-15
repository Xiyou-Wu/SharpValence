import Lean_Code.Proofs.Local.Segment
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! R2 §2 lines 223–260. The Schur complement and clipped angle
formula with a distinguished edge, including the closed orthant. -/
noncomputable section
namespace CFMPA.Global.Schur
open CFMP7 Real Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def diag (a : ℝ) : Mat := !![1,-a;-a,1]
def off (b c p q : ℝ) : Mat := !![-b,-c;-p,-q]
def result (a b c p q f : ℝ) : Mat :=
  (1/(a^2-1)) • !![Gram.face a b p,Gram.num a b c p q f;
    Gram.num a b c p q f,Gram.face a c q]

theorem blocks (a b c p q f : ℝ) :
    let G := Gram.matrix a b c p q f
    let i : Fin 2 → Fin 4 := ![0,1]
    let j : Fin 2 → Fin 4 := ![2,3]
    G.submatrix i i = diag a ∧ G.submatrix i j = off b c p q ∧
    G.submatrix j i = (off b c p q)ᵀ ∧ G.submatrix j j = diag f := by
  intro G i j
  refine ⟨?_,?_,?_,?_⟩ <;> ext x y <;> fin_cases x <;> fin_cases y <;> rfl

theorem det_diag (a : ℝ) : (diag a).det = 1-a^2 := by
  simp [Matrix.det_fin_two,diag]; ring

theorem inverse {a : ℝ} (ha : 1 < a) :
    (diag a)⁻¹ = (-(1/(a^2-1))) • (!![1,a;a,1] : Mat) := by
  have hn : a^2-1 ≠ 0 := by nlinarith
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

theorem complement {a : ℝ} (ha : 1 < a) (b c p q f : ℝ) :
    diag f - (off b c p q)ᵀ * (diag a)⁻¹ * off b c p q =
    diag f + (1/(a^2-1)) • ((!![b,p;c,q] : Mat) * !![1,a;a,1] * !![b,c;p,q]) ∧
    diag f + (1/(a^2-1)) • ((!![b,p;c,q] : Mat) * !![1,a;a,1] * !![b,c;p,q]) =
      result a b c p q f := by
  have hn : a^2-1 ≠ 0 := by nlinarith
  rw [inverse ha]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diag,off,result,Matrix.mul_apply,Fin.sum_univ_two,Gram.face,Gram.num] <;>
    field_simp <;> ring

theorem schur {a : ℝ} (ha : 1 < a) (b c p q f : ℝ) :
    diag f - (off b c p q)ᵀ * (diag a)⁻¹ * off b c p q = result a b c p q f :=
  (complement ha b c p q f).1.trans (complement ha b c p q f).2

theorem det_result {a : ℝ} (ha : 1 < a) (b c p q f : ℝ) :
    (result a b c p q f).det = Gram.delta a b c p q f / (a^2-1) := by
  have hn : a^2-1 ≠ 0 := by nlinarith
  rw [result,Matrix.det_smul,Matrix.det_fin_two]
  rw [Fintype.card_fin]
  field_simp
  have he := Gram.gram a b c p q f
  rw [pow_two (Gram.num a b c p q f)] at he
  exact he

theorem face_bound {a b p : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p) :
    (b+p)^2 ≤ Gram.face a b p := by
  unfold Gram.face
  nlinarith only [ha,mul_nonneg (sub_nonneg.mpr ha)
    (mul_nonneg (zero_le_one.trans hb) (zero_le_one.trans hp))]

theorem bounds {a b c p q : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (b+p)^2 ≤ Gram.face a b p ∧ (c+q)^2 ≤ Gram.face a c q ∧
    0 < √(Gram.face a b p * Gram.face a c q) :=
  ⟨face_bound ha hb hp, face_bound ha hc hq,
    sqrt_pos.mpr (mul_pos (Gram.face_pos ha hb hp) (Gram.face_pos ha hc hq))⟩

theorem clip (a b c p q f : ℝ) :
    Gram.angle a b c p q f = arccos (max (-1) (min 1 (Gram.num a b c p q f /
      √(Gram.face a b p * Gram.face a c q)))) := by
  unfold Gram.angle
  generalize Gram.num a b c p q f / _ = r
  rcases le_total 1 r with h|h
  · rw [min_eq_left h,max_eq_right (by norm_num),arccos_one,arccos_of_one_le h]
  rw [min_eq_right h]
  rcases le_total (-1) r with hr|hr
  · rw [max_eq_right hr]
  rw [max_eq_left hr,arccos_of_le_neg_one hr,arccos_neg_one]

theorem collapsed {b c p q : ℝ} (f : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Gram.num 1 b c p q f = (b+p)*(c+q) ∧
    (b+p)*(c+q) = √(Gram.face 1 b p * Gram.face 1 c q) ∧
    Gram.angle 1 b c p q f = 0 := by
  refine ⟨by unfold Gram.num; ring,?_,Gram.angle_zero b c p q f hb hc hp hq⟩
  rw [show Gram.face 1 b p * Gram.face 1 c q = ((b+p)*(c+q))^2 by unfold Gram.face;ring,
    sqrt_sq (mul_nonneg (by linarith) (by linarith))]

theorem ratio_iff {a b c p q f : ℝ} (ha : 1 < a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Gram.num a b c p q f / √(Gram.face a b p * Gram.face a c q) ∈ Set.Ioo (-1:ℝ) 1 ↔
      0 < Gram.delta a b c p q f :=
  ⟨fun h => (Local.interior_iff ha hb hc hp hq).mp
    ⟨arccos_pos.mpr h.2,arccos_lt_pi.mpr h.1⟩,Gram.angle_domain ha hb hc hp hq⟩

theorem sine {ℓ b c p q f : ℝ} (h : 0 ≤ ℓ) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hΔ : 0 ≤ Gram.delta (cosh ℓ) b c p q f) :
    sin (Gram.angle (cosh ℓ) b c p q f) =
    sinh ℓ * √(Gram.delta (cosh ℓ) b c p q f /
      (Gram.face (cosh ℓ) b p * Gram.face (cosh ℓ) c q)) := by
  have hs : 0 ≤ sinh ℓ := by rw [Real.sinh_eq]; exact div_nonneg (sub_nonneg.mpr
    (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  rw [Gram.sin_angle (Local.cosh_ge ℓ) hb hc hp hq hΔ,← Real.sinh_sq,sqrt_sq hs,
    Real.sqrt_div hΔ,mul_div_assoc]

end CFMPA.Global.Schur
