import Lean_Code.Foundations.Descent.CapPacking
import Lean_Code.Foundations.Descent.IdealRay
import Lean_Code.Foundations.Descent.WallEstimate

/-! Exterior caps of supporting planes. The useful radius is the
reciprocal Euclidean norm of the spatial normal, not its angular diameter. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

def size (n : V4) : ℝ := Real.sqrt (1 + (n 0)^2)
def pole (n : V4) : Space := fun i => n i.succ / size n

theorem size_sq (n : V4) : size n ^ 2 = 1 + (n 0)^2 := Real.sq_sqrt (by positivity)
theorem size_one (n : V4) : 1 ≤ size n := by
  have hp : 0 ≤ size n := Real.sqrt_nonneg _
  nlinarith [size_sq n, sq_nonneg (n 0)]
theorem size_pos (n : V4) : 0 < size n := lt_of_lt_of_le one_pos (size_one n)
theorem size_gt (n : V4) : n 0 < size n := by
  nlinarith [size_sq n,size_pos n]

theorem pole_unit {n : V4} (hn : lorentz n n = 1) : ∑ j, (pole n j)^2 = 1 := by
  rw [Fin.sum_univ_three]
  change (n 1/size n)^2 + (n 2/size n)^2 + (n 3/size n)^2 = 1
  have h := size_pos n
  field_simp
  unfold lorentz at hn
  linarith [size_sq n]

theorem pole_sep {n m : V4} (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (h : lorentz n m ≤ -1) :
    (1/size n)^2 + (1/size m)^2 ≤ chordSq (pole n) (pole m) := by
  have hn' := size_pos n
  have hm' := size_pos m
  have he : chordSq (pole n) (pole m) = 2 - 2 * (lorentz n m + n 0*m 0) / (size n * size m) := by
    have hu := pole_unit hn
    have hv := pole_unit hm
    have he : ∑ i, pole n i * pole m i = (lorentz n m + n 0*m 0)/(size n * size m) := by
      rw [Fin.sum_univ_three]
      change (n 1/size n)*(m 1/size m)+(n 2/size n)*(m 2/size m)+(n 3/size n)*(m 3/size m) = _
      unfold lorentz
      field_simp
      ring
    rw [show 2*(lorentz n m + n 0*m 0)/(size n * size m) =
        2*((lorentz n m + n 0*m 0)/(size n * size m)) by ring, ← he]
    simp only [chordSq,Fin.sum_univ_three] at hu hv ⊢
    linarith
  rw [he]
  field_simp
  have aux : 0 ≤ (n 0*size m - m 0*size n)^2 - 2 * lorentz n m * size n * size m := by
    have h' : lorentz n m ≤ 0 := by linarith
    exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn'.le) hm'.le) (sq_nonneg _))
  linear_combination aux - (size m)^2 * size_sq n - (size n)^2 * size_sq m

private theorem pole_formula {u : Space} {n : V4}
    (hu : ∑ i, u i ^ 2 = 1) (hn : lorentz n n = 1) :
    chordSq u (pole n) * (size n)^2 =
      2 * (size n - n 0) * size n + 2 * (-lorentz (light u) n) * size n := by
  have hp := pole_unit hn
  have hh := size_pos n
  have he : (∑ i, u i*pole n i) * size n = lorentz (light u) n + n 0 := by
    rw [Fin.sum_univ_three]
    change (u 0*(n 1/size n)+u 1*(n 2/size n)+u 2*(n 3/size n))*size n =
      -(1*n 0) + u 0*n 1 + u 1*n 2 + u 2*n 3 + n 0
    field_simp
    ring
  have hc : chordSq u (pole n) = 2 - 2 * ∑ i, u i*pole n i := by
    simp only [chordSq,Fin.sum_univ_three] at hu hp ⊢
    linarith
  rw [hc]
  linear_combination -2 * size n * he

theorem pole_close {x : H} {n : V4} {u : Space} {D : ℝ} (hd : 0 ≤ D)
    (hn : lorentz n n = 1) (hp : 0 < n 0)
    (hu : ∑ j, (u j)^2 = 1) (h1 : 0 < -lorentz (light u) x.val)
    (h2 : (-lorentz (light u) x.val)*x.val 0 ≤ 1) (hx : |lorentz n x.val| ≤ D) :
    chordSq u (pole n) < ((4+2*(D+1)^2)*(1/size n))^2 := by
  let A := 1+(D+1)^2
  have hA : 0 < A := by unfold A; positivity
  have he : -lorentz (light u) n ≤ A * (-lorentz (light u) x.val) :=
    wall_estimate x hd hn (light_null hu).le hx h1
  let o : V4 := ![1,0,0,0]
  have ho : lorentz o o ≤ 0 := by norm_num [o,lorentz,show ![(1:ℝ),0,0,0] 2 = 0 by rfl,show ![(1:ℝ),0,0,0] 3 = 0 by rfl]
  have hv : ∀ v, -lorentz o v = v 0 := by intro v; norm_num [o,lorentz,show ![(1:ℝ),0,0,0] 2 = 0 by rfl,show ![(1:ℝ),0,0,0] 3 = 0 by rfl]
  have hb : n 0 ≤ A * x.val 0 := by
    simpa only [hv] using wall_estimate x hd hn ho hx (by rw [hv]; exact x.property.2)
  have ht := x.property.2
  have hs : size n ≤ (A+1)*x.val 0 := by
    have hu' := x.property.1
    unfold lorentz at hu'
    have h0 : 1 ≤ x.val 0 := by
      nlinarith [sq_nonneg (x.val 1),sq_nonneg (x.val 2),sq_nonneg (x.val 3)]
    nlinarith [size_sq n, size_pos n]
  have b1 : (size n - n 0)*size n ≤ 1 := by
    nlinarith [size_sq n, mul_nonneg (sub_nonneg.mpr (size_gt n).le) hp.le]
  have b2 : -lorentz (light u) n * size n ≤ A*(A+1) := by
    apply (mul_le_mul he hs (size_pos n).le (mul_pos hA h1).le).trans
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ A*(A+1))]
  have hh := size_pos n
  rw [← mul_div_assoc, mul_one, div_pow, lt_div_iff₀ (by positivity),pole_formula hu hn]
  change _ < (4+2*(D+1)^2)^2
  rw [show 4+2*(D+1)^2 = 2+2*A by unfold A; ring]
  nlinarith

end
end CFMP7.Descent.Rigidity
