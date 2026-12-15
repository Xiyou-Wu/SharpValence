import Lean_Code.Foundations.Geometry.AxisDisks
import Lean_Code.Foundations.Annulus.PlanePacking

/-! R1 §4. Signed circle tangencies give the same contact formula at either
wall and at a pair of finite disks. Only the open disks must be disjoint. -/
noncomputable section
namespace CFMP7.Annulus.Signed
open Real Ball Spec Winding Metric

private theorem tangent_point {x y : ℂ} {a b : ℝ} (hn : a+b ≠ 0)
    (he : ‖x-y‖^2 = (a+b)^2) :
    ∃ z : ℂ, ‖z-x‖ = |a| ∧ ‖z-y‖ = |b| := by
  have hd : ‖x-y‖ = |a+b| := by
    rw [← Real.sqrt_sq (norm_nonneg (x-y)), he, Real.sqrt_sq_eq_abs]
  have hc : (a : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast hn
  let z := ((b : ℂ)*x + (a : ℂ)*y) / ((a : ℂ) + (b : ℂ))
  have hx : z-x = (a : ℂ)*(y-x)/↑(a+b) := by
    unfold z
    rw [Complex.ofReal_add]
    field_simp
    ring
  have hy : z-y = (b : ℂ)*(x-y)/↑(a+b) := by
    unfold z
    rw [Complex.ofReal_add]
    field_simp
    ring
  refine ⟨z,?_,?_⟩
  · rw [hx, norm_div, norm_mul, norm_sub_rev, hd, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hn)]
  · rw [hy, norm_div, norm_mul, hd, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hn)]

variable {V : Type} {D : Ball.Complex V} {v : Tet V} {p : V → V3} {n : V → V4}
  (S : Signed v p n)

def center (i : V) := (S.r i : ℂ) * rayOf (n i)

theorem bounds (hp : Representative D p) {i : V} (hi : away v i) :
    1 ≤ ‖S.center i‖ - S.r i ∧ ‖S.center i‖ + S.r i ≤ exp S.H := by
  have hr := S.range i hi
  have h₀ := S.identity i (v 0)
  have h₁ := S.identity i (v 1)
  simp only [S.zeroL, S.zeroR, mul_zero, sub_zero, S.left, S.right] at h₀ h₁
  have hpos : 0 < 2 * S.r i := by linarith [hr.1]
  have hl := mul_nonneg hpos.le (sub_nonneg.mpr (X_ge hp hi.1))
  have hu := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hpos.le (neg_nonpos.mpr (exp_pos S.H).le))
    (sub_nonneg.mpr (X_ge hp hi.2))
  unfold center
  constructor
  · nlinarith only [hl,h₀,hr.1,norm_nonneg ((S.r i : ℂ) * rayOf (n i))]
  · nlinarith only [hu,h₁,hr.2,norm_nonneg ((S.r i : ℂ) * rayOf (n i))]

theorem separated (hp : Representative D p) {i j : V} (hi : away v i)
    (hj : away v j) (hij : i ≠ j) : S.r i + S.r j ≤ ‖S.center i - S.center j‖ := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (S.range i hi).1.le) (S.range j hj).1.le) (sub_nonneg.mpr (X_ge hp hij))
  have hn := norm_nonneg (S.center i - S.center j)
  unfold center at *
  nlinarith only [h, S.identity i j, hn]

theorem disjoint (hp : Representative D p) {i j : V} (hi : away v i)
    (hj : away v j) (hij : i ≠ j) :
    Disjoint (ball (S.center i) (S.r i)) (ball (S.center j) (S.r j)) := by
  rw [Set.disjoint_left]
  intro z hz hw
  rw [mem_ball,dist_comm,dist_eq_norm] at hz
  rw [mem_ball,dist_eq_norm] at hw
  exact (S.separated hp hi hj hij).not_gt
    ((norm_sub_le_norm_sub_add_norm_sub (S.center i) z (S.center j)).trans_lt (add_lt_add hz hw))

private theorem sum_ne {i j : V} (hij : i ≠ j) : S.r i + S.r j ≠ 0 := by
  have hr (k) (hk : k ≠ v 1) : 0 < S.r k ∧ S.r k < exp S.H := by
    by_cases h : k = v 0
    · rw [h,S.left]
      exact ⟨zero_lt_one, one_lt_exp_iff.mpr S.pos⟩
    exact S.range k ⟨h,hk⟩
  by_cases hi : i = v 1
  · rw [hi, S.right]
    exact ne_of_lt (by linarith [(hr j (hi ▸ hij.symm)).2])
  by_cases hj : j = v 1
  · rw [hj, S.right]
    exact ne_of_lt (by linarith [(hr i hi).2])
  exact (add_pos (hr i hi).1 (hr j hj).1).ne'

theorem contact (hp : Representative D p) {x y : V} (h : rim D x y) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ i, i = x ∨ i = y → ‖z-S.center i‖ = |S.r i| := by
  have hxy : x ≠ y := h.choose_spec.1.1
  have hx := hp.2.1 x y hxy
  rw [if_pos h] at hx
  have he := S.identity x y
  rw [hx,sub_self,mul_zero,sub_eq_zero] at he
  obtain ⟨z,hz,hw⟩ := tangent_point (S.sum_ne hxy) he
  refine ⟨z,?_,fun i hi => ?_⟩
  · intro h0
    rw [h0,zero_sub,norm_neg] at hz
    by_cases ha : x = v 0
    · simp [ha,S.zeroL,S.left] at hz
    by_cases hb : x = v 1
    · simp [hb,S.zeroR,S.right] at hz
      exact (exp_pos S.H).ne hz
    rw [abs_of_pos (S.range x ⟨ha,hb⟩).1] at hz
    change ‖S.center x‖ = S.r x at hz
    linarith [(S.bounds hp ⟨ha,hb⟩).1]
  · rcases hi with rfl | rfl
    · exact hz
    · exact hw

include S in
theorem chart [Fintype V] [DecidableEq V] (hp : Representative D p) :
    ∃ C : Chart D v n, Real.cosh C.H = Ball.X p (v 0) (v 1) := by
  classical
  let T := Finset.univ.filter (away v)
  have hm (i) : i ∈ T ↔ away v i := by simp [T]
  have hr (i) (hi : i ∈ T) := (S.range i ((hm i).mp hi)).1
  have hb (i) (hi : i ∈ T) := S.bounds hp ((hm i).mp hi)
  have hd (i) (hi : i ∈ T) (j) (hj : j ∈ T) :=
    S.disjoint hp ((hm i).mp hi) ((hm j).mp hj)
  refine ⟨⟨S.H,S.pos,T,hm,S.center,S.r,S.zeroL,S.zeroR,fun _ _ => rfl,hr,hb,?_,
    plane_packing S.pos hr hb hd⟩, S.height⟩
  intro x y h
  obtain ⟨z,hz,ht⟩ := S.contact hp h
  refine ⟨z,hz,?_⟩
  intro i hi
  have he := ht i hi
  refine ⟨?_,?_,?_⟩
  · intro h₀
    simp [h₀,center,S.zeroL,S.left] at he
    rw [he,log_one]
  · intro h₁
    simp [h₁,center,S.zeroR,S.right,abs_of_pos (exp_pos S.H)] at he
    rw [he,log_exp]
  · intro hT
    rw [mem_closedBall,dist_eq_norm,he,abs_of_pos (hr i hT)]

end CFMP7.Annulus.Signed
