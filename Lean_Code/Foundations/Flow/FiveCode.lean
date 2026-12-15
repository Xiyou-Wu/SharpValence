import Lean_Code.Foundations.Flow.ShortControl

/-! A planar spherical-code estimate for five disks touching both
    walls. Summing a positive-definite degree-two polynomial avoids
    ordering the rays or using a planar separation theorem. -/
namespace CFMP7.Flow
open Ball Annulus Real Finset Winding
noncomputable section

private theorem outer_nonneg (x : Fin 5 → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j := by
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

theorem five_code (x y : Fin 5 → ℝ) (R : ℝ) (hr : 0 < R)
    (hu : ∀ i, x i ^ 2 + y i ^ 2 = R) :
    ∃ i j, i ≠ j ∧ R/16 < x i*x j + y i*y j := by
  let T (i j : Fin 5) := x i * x j + y i * y j
  let P (t : ℝ) := 2*t*(t+R)-R^2
  let a i := x i ^ 2 - y i ^ 2
  let b i := 2*x i*y i
  have he (i j : Fin 5) :
      P (T i j) = a i*a j + b i*b j + 2*R * (x i*x j + y i*y j) := by
    have hh := congrArg₂ (· * ·) (hu i) (hu j)
    unfold P T a b
    linarith only [hh]
  have hl : 0 ≤ ∑ i, ∑ j, P (T i j) := by
    simp only [he,Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum (a := 2*R),Finset.sum_add_distrib]
    exact add_nonneg (add_nonneg (outer_nonneg a) (outer_nonneg b))
      (mul_nonneg (by positivity) (add_nonneg (outer_nonneg x) (outer_nonneg y)))
  by_contra! h
  have upper (i j : Fin 5) :
      P (T i j) ≤ (if j = i then 19/5 * R^2 else 0) - 4/5 * R^2 := by
    by_cases hn : j = i
    · subst j
      rw [if_pos rfl,show T i i = R by simpa [T,sq] using hu i]
      unfold P
      exact le_of_eq (by ring)
    rw [if_neg hn]
    have ht : T i j ≤ R/16 := h i j (Ne.symm hn)
    have h0 : 0 ≤ T i j + R := by
      unfold T
      nlinarith only [hu i,hu j,sq_nonneg (x i+x j),sq_nonneg (y i+y j)]
    unfold P
    nlinarith only [mul_le_mul_of_nonneg_right ht h0,
      mul_le_mul_of_nonneg_right ht hr.le,sq_nonneg R]
  have hh := le_trans hl (sum_le_sum (fun i _ => sum_le_sum (fun j _ => upper i j)))
  simp [Finset.sum_sub_distrib] at hh
  nlinarith only [hh,sq_pos_of_pos hr]

def Five (D : Ball.Complex V) (x y : V) : Prop :=
  ∃ a : Fin 5 → V, Function.Injective a ∧ ∀ j, rim D x (a j) ∧ rim D (a j) y

variable {V : Type} {D : Ball.Complex V} {v t : Tet V}
  {p : V → V3} {R : Frames} {n : V → Spec.V4}

theorem Five.small (h : Five D (v 0) (v 1)) (hi : inner D (v 0) (v 1))
    (hp : Representative D p) (ha : Aligned (n (v 0)) (n (v 1)))
    (hu : ∀ j, Spec.lorentz (n j) (n j) = 1)
    (hl : ∀ i j, -Spec.lorentz (n i) (n j) = X p i j) :
    X p (v 0) (v 1) < 47/17 := by
  obtain ⟨a,inj,hr⟩ := h
  let A := X p (v 0) (v 1)
  have hA : 1 < A := axis_lower hp hi
  have hd : 0 < A^2-1 := by nlinarith
  let r := (A+1)^2/(A^2-1)
  have hR : 0 < r := by unfold r; positivity
  have hx (j) : X p (v 0) (a j) = 1 := by
    have h1 := (hr j).1
    simpa [h1] using hp.2.1 _ _ h1.choose_spec.1.1
  have hy (j) : X p (v 1) (a j) = 1 := by
    have h1 := (hr j).2
    have hh : X p (a j) (v 1) = 1 := by simpa [h1] using hp.2.1 _ _ h1.choose_spec.1.1
    rw [← hl,show Spec.lorentz (n (v 1)) (n (a j)) = Spec.lorentz (n (a j)) (n (v 1)) by unfold Spec.lorentz; ring,hl,hh]
  have he (i : Fin 5) : n (a i) 1 ^ 2 + n (a i) 2 ^ 2 = r := by
    have hh := ha.face (hu (a i))
    rw [hl,hl,hl,hx,hy] at hh
    unfold r
    rw [eq_div_iff hd.ne']
    unfold Gram.face at hh
    unfold A
    linarith only [hh]
  obtain ⟨i,j,hij,H⟩ := five_code _ _ r hR he
  have hh := ha.project (n (a i)) (n (a j))
  simp only [hl,hx,hy] at hh
  unfold Gram.num xy at hh
  have hc : 1 ≤ X p (a i) (a j) := X_ge hp (inj.ne hij)
  have ht := mul_lt_mul_of_pos_left H hd
  have heq : (A^2-1) * (r/16) = (A+1)^2/16 := by
    unfold r
    rw [← mul_div_assoc,mul_div_cancel₀ _ hd.ne']
  rw [heq] at ht
  change A < 47/17
  have hk := mul_le_mul_of_nonneg_left hc hd.le
  unfold A at ht hk hA ⊢
  nlinarith only [hh,ht,hk,hA]

end
end CFMP7.Flow
