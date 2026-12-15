import Lean_Code.Proofs.Global.Field

/-! Jacobi's determinant derivative for a smooth path through an invertible
matrix, stated entrywise to avoid a choice of matrix norm. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_identity_deriv (B : ℝ → Matrix ι ι ℝ) (b : Matrix ι ι ℝ) (t : ℝ)
    (hB : B t = 1) (hd : ∀ i j, HasDerivAt (fun z => B z i j) (b i j) t) :
    HasDerivAt (fun z => (B z).det) b.trace t := by
  classical
  have he (σ : Equiv.Perm ι) := (HasDerivAt.fun_finset_prod (u := Finset.univ)
    (fun i _ => hd (σ i) i)).const_mul ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => he σ
  simp only [Matrix.det_apply']
  convert hh using 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hB,Matrix.trace]
  · intro σ _ hn
    have hm (i : ι) : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_cases h : σ i = i
      · by_contra! hfix
        exact hn (Equiv.ext fun j => by
          by_cases hj : j = i
          · subst j; exact h
          · exact hfix j hj)
      exact ⟨σ i,h,σ.injective.ne h⟩
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j,hji,hj⟩ := hm i
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩) (by
      rw [hB, Matrix.one_apply, if_neg hj]),zero_smul]
  · simp

theorem det_deriv (B : ℝ → Matrix ι ι ℝ) (b : Matrix ι ι ℝ) (t : ℝ)
    (hB : IsUnit (B t).det) (hd : ∀ i j, HasDerivAt (fun z => B z i j) (b i j) t) :
    HasDerivAt (fun z => (B z).det) ((B t).det * ((B t)⁻¹ * b).trace) t := by
  have hh (i j : ι) :
      HasDerivAt (fun z => ((B t)⁻¹ * B z) i j) (((B t)⁻¹ * b) i j) t := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (hd k j).const_mul _
  have hx := (det_identity_deriv (fun z => (B t)⁻¹ * B z) ((B t)⁻¹ * b) t
    (Matrix.nonsing_inv_mul _ hB) hh).const_mul (B t).det
  have he (z : ℝ) : (B t).det * ((B t)⁻¹ * B z).det = (B z).det := by
    rw [← Matrix.det_mul,← mul_assoc,Matrix.mul_nonsing_inv _ hB,one_mul]
  simpa only [he] using hx

end CFMPA.Density
