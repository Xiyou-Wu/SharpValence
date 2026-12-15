import Lean_Code.Proofs.Volume.Defect

/-! R2, disagreement: a sharp quadratic estimate near the origin by
the one-variable mean value theorem applied to the Taylor residual. -/
noncomputable section
namespace CFMPA.Volume
open Real Set CFMPA.Global

theorem norm_sq_le (x : Six) : ‖x‖^2 ≤ sq x := by
  obtain ⟨i,hi,hu⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => |x i|) Finset.univ_nonempty
  have hn : ‖x‖ ≤ |x i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j =>
    hu j (Finset.mem_univ _)
  have he := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [sq_abs] at he
  exact he.trans (Finset.single_le_sum (f:=fun i => x i ^ 2) (fun j _ => sq_nonneg _) hi)

private theorem segment_norm {x y : Six} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖x + t • (y-x)‖ ≤ r := by
  have he : x + t • (y-x) = (1-t) • x + t • y := by
    rw [sub_smul,one_smul,smul_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1]

theorem quadratic_estimate :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
    ∀ (v r : ℝ), r ≤ ρ → ∀ x y : Six, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    ‖x‖ ≤ r → ‖y‖ ≤ r →
    |obj (cov (2*v)) (angle x) y - obj (cov (2*v)) (angle x) x - sq (y-x)/4| ≤
      K*r^2*sq (y-x) := by
  obtain ⟨ρ,K,hρ,hK,h⟩ := defect_lip
  refine ⟨ρ,3*K,hρ,by positivity,?_⟩
  intro v r hr x y hp hq hx hy
  let d := y-x
  let w (t : ℝ) := x + t • d
  let f (t : ℝ) := cov (2*v) (w t) - t * angleForm x d - t^2*(sq d/2)
  let g (t : ℝ) := angleForm (w t) d - angleForm x d - t*sq d
  have hw (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (i : I) : 0 < w t i := by
    simp only [w,d,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    linarith only [mul_pos (sub_pos.mpr ht.2) (hp i),mul_pos ht.1 (hq i)]
  have hf : ContinuousOn f (Icc 0 1) := by
    have hc := cov_cont (2*v)
    unfold f w
    fun_prop
  have hg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have hline : HasDerivAt w d t := by
      simpa [w] using (((hasDerivAt_id' t).smul_const d).const_add x)
    have h₁ := (cov_deriv (2*v) _ (hw t ht)).comp_hasDerivAt t hline
    have h₂ := (hasDerivAt_id' t).mul_const (angleForm x d)
    have h₃ := (hasDerivAt_pow 2 t).mul_const (sq d/2)
    unfold f g
    convert (h₁.sub h₂).sub h₃ using 1
    norm_num
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hf hg
  have hnorm : ‖w t-x‖ ≤ ‖d‖ := by
    rw [show w t - x = t • d by unfold w; abel,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hj (i : I) : |d i * angle (w t) i - d i * angle x i - t*d i^2| ≤ K*r^2*sq d := by
    have ha := h r hr x (w t) hp (hw t ht) hx (segment_norm hx hy (Ioo_subset_Icc_self ht)) i
    have hh := ha.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    have hi : |d i| ≤ ‖d‖ := norm_le_pi_norm d i
    have hu := mul_le_mul hi hh (abs_nonneg _) (norm_nonneg _)
    rw [← abs_mul,show w t i - x i = t*d i by simp [w]] at hu
    rw [show d i * angle (w t) i - d i * angle x i - t*d i^2 =
      d i*(angle (w t) i - angle x i - t*d i) by ring]
    have hb := mul_le_mul_of_nonneg_left (norm_sq_le d) (by positivity : 0 ≤ K*r^2)
    exact hu.trans (by linarith only [hb])
  have hbound : |g t| ≤ 6*(K*r^2*sq d) := by
    unfold g
    rw [angleForm_apply,angleForm_apply,sq,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hj i)).trans_eq ?_)
    simp [sq]
  rw [he] at hbound
  have hw₀ : w 0 = x := by simp [w]
  have hw₁ : w 1 = y := by simp [w,d]
  have hform : angleForm x d = (∑ i, y i * angle x i) - ∑ i, x i * angle x i := by
    simp only [angleForm_apply,d,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp only [f,hw₀,hw₁,hform,one_mul,one_pow,zero_mul,sub_zero,div_one] at hbound
  norm_num at hbound
  change |obj _ _ _ - obj _ _ _ - sq d/4| ≤ _ * sq d
  unfold obj
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hbound]

end CFMPA.Volume
