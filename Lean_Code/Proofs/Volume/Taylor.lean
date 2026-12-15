import Lean_Code.Proofs.Volume.Global
import Lean_Code.Proofs.Hessian.Correction

/-! R2 §9, radial integration of the first angular correction, keeping
the six positions distinct. -/
noncomputable section
namespace CFMPA.Volume
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global Set

def lin (x : Six) (i : I) :=
  let y := fun j => (x (Slot.perm (Flags.pick i) j))^2;
  -(y 0)/24 + (y 5 - (y 1+y 2+y 3+y 4))/8

def sq (x : Six) := ∑ i, (x i)^2

def TaylorBound (ρ B : ℝ) := ∀ (x : Six) (r : ℝ), 0 < r → r ≤ ρ →
  (∀ i, 0 < x i) → (∀ i, x i ≤ r) → ∀ i, |angle x i / x i - (1 + lin x i)| ≤ B*r^4

theorem taylor_exists : ∃ ρ B, 0 < ρ ∧ 0 < B ∧ TaylorBound ρ B := by
  obtain ⟨ρ,B,hr,hB,h⟩ := Hessian.local_expansion
  refine ⟨ρ,B,hr,hB,?_⟩
  intro x r hp hρ hx hr' i
  simpa only [lin,neg_div,← add_assoc,← sub_eq_add_neg] using h x r hp hρ hx hr' i

theorem lin_scale (x : Six) (t : ℝ) (i : I) : lin (t • x) i = t^2 * lin x i := by
  simp only [lin,Pi.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 600000 in
theorem lin_sum (x : Six) : (∑ i, x i ^ 2 * lin x i) = 8 * Q x := by
  simp only [Fin.sum_univ_succ,lin,Q,adj,opp]
  ring!

theorem lin_bound {x : Six} {r : ℝ} (hx : ∀ i, 0 < x i) (hr : ∀ i, x i ≤ r)
    (i : I) : |lin x i| ≤ r^2 := by
  let y := fun j => (x (Slot.perm (Flags.pick i) j))^2
  have h (j : I) : 0 ≤ y j ∧ y j ≤ r^2 :=
    ⟨sq_nonneg _,pow_le_pow_left₀ (hx _).le (hr _) 2⟩
  change |-(y 0)/24 + (y 5 - (y 1+y 2+y 3+y 4))/8| ≤ r^2
  rw [abs_le]
  constructor <;> linarith only [h 0,h 1,h 2,h 3,h 4,h 5]

theorem angle_cubic {ρ B r : ℝ} (h : TaylorBound ρ B) (hB : 0 < B) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hr₂ : r ≤ ρ) {x : Six} (hx : ∀ i, 0 < x i) (hr' : ∀ i, x i ≤ r)
    (i : I) : |angle x i - x i| ≤ (B+1)*r^3 := by
  have hp := h x r hr hr₂ hx hr' i
  have hu : B*r^4 ≤ B*r^2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr₁
    (by norm_num : 2 ≤ 4)) hB.le
  have hv : |angle x i / x i - 1| ≤ (B+1)*r^2 := by
    rw [abs_le]
    constructor <;> linarith only [hu,abs_le.mp hp,abs_le.mp (lin_bound hx hr' i)]
  have he := mul_le_mul hv (hr' i) (hx i).le (by positivity)
  rw [← show (angle x i / x i - 1) * x i = angle x i - x i by
    rw [sub_mul,div_mul_cancel₀ _ (hx i).ne',one_mul],abs_mul,abs_of_pos (hx i)]
  exact he.trans_eq (by ring)

theorem radial_derivative_bound {ρ B r : ℝ} (h : TaylorBound ρ B) (hr : 0 < r)
    (hr₂ : r ≤ ρ) {x : Six} (hx : ∀ i, 0 < x i) (hr' : ∀ i, x i ≤ r)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    |angleForm (t • x) x - (t*sq x + 8*t^3*Q x)| ≤ 6*B*r^6 := by
  have hv (i : I) : 0 < (t • x) i := mul_pos ht.1 (hx i)
  have hw (i : I) : (t • x) i ≤ r :=
    (mul_le_of_le_one_left (hx i).le ht.2.le).trans (hr' i)
  have he (i : I) :
      |x i * angle (t • x) i - (t*x i ^ 2 + t^3*(x i ^ 2 * lin x i))| ≤ B*r^6 := by
    have hu := h (t • x) r hr hr₂ hv hw i
    rw [lin_scale] at hu
    have hm := mul_le_mul (mul_le_mul (hr' i) (hw i) (hv i).le hr.le) hu
      (abs_nonneg _) (by positivity)
    rw [← abs_of_pos (mul_pos (hx i) (hv i)),← abs_mul] at hm
    refine le_trans (le_of_eq ?_) (hm.trans_eq (by ring))
    congr 1
    have hne := (hv i).ne'
    rw [mul_sub,mul_assoc, mul_div_cancel₀ _ hne]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [angleForm_apply,show 8*t^3*Q x = t^3*(8*Q x) by ring,← lin_sum]
  unfold sq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_)
  simp [mul_assoc]

theorem cov_expansion {c : Six → ℝ} (hcont : ContinuousOn c orthant)
    (hd : ∀ x : Six, (∀ i, 0 < x i) → HasFDerivAt c (angleForm x) x)
    {ρ B r : ℝ} (h : TaylorBound ρ B) (hr : 0 < r) (hr₂ : r ≤ ρ)
    {x : Six} (hx : ∀ i, 0 < x i) (hr' : ∀ i, x i ≤ r) :
    |c x - (c 0 + sq x/2 + 2*Q x)| ≤ 6*B*r^6 := by
  let f (t : ℝ) := c (t • x) - (t^2 * (sq x / 2) + t^4 * (2*Q x))
  let g (t : ℝ) := angleForm (t • x) x - (t*sq x+8*t^3*Q x)
  have hf : ContinuousOn f (Icc 0 1) := by
    refine ContinuousOn.sub (hcont.comp (f:=fun t : ℝ => t • x) (by fun_prop) ?_) (by fun_prop)
    exact fun _ ht i => mul_nonneg ht.1 (hx i).le
  have hg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have hline : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    have h₁ := (hd _ (fun i => (show 0 < (t • x) i from mul_pos ht.1 (hx i)))).comp_hasDerivAt t hline
    have h₂ := ((hasDerivAt_pow 2 t).mul_const (sq x/2)).add ((hasDerivAt_pow 4 t).mul_const (2*Q x))
    unfold f g
    convert h₁.sub h₂ using 1
    norm_num
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hf hg
  have hu : |g t| ≤ 6*B*r^6 := radial_derivative_bound h hr hr₂ hx hr' ht
  rw [he] at hu
  simp [f] at hu
  exact le_trans (le_of_eq (congrArg abs (by ring))) hu

end CFMPA.Volume
