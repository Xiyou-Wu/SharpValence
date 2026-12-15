import Lean_Code.Foundations.Geometry.Block

/-! R2 Proposition 12.1, the positive supporting vector. -/
noncomputable section
namespace CFMPA.Tilt
open CFMP7.Realization Finset
variable (A : Gram) {x : Vec}

theorem lower_row {a : ℝ} (ha : ∀ i j, i ≠ j → -a ≤ A.g i j)
    (hx : x ∈ stdSimplex ℝ Idx) (i : Idx) :
    (1+a) * x i - a ≤ row A x i := by
  calc
    _ = ∑ j, ((if j = i then (1+a)*x j else 0) - a*x j) := by
      rw [sum_sub_distrib, ← mul_sum,hx.2]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        rw [if_pos rfl,A.diag]
        linarith
      · rw [if_neg h]
        linarith [mul_le_mul_of_nonneg_left (ha i j (Ne.symm h)) (hx.1 j)]

theorem upper_row {u : ℝ} (hu : ∀ i j, i ≠ j → A.g i j ≤ -u)
    (hx : x ∈ stdSimplex ℝ Idx) (i : Idx) :
    row A x i ≤ (1+u) * x i - u := by
  calc
    _ ≤ ∑ j, ((if j = i then (1+u)*x j else 0) - u*x j) := by
      apply sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        rw [if_pos rfl,A.diag]
        linarith
      · rw [if_neg h]
        linarith [mul_le_mul_of_nonneg_left (hu i j (Ne.symm h)) (hx.1 j)]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum,hx.2]
      simp

private theorem perturb (x : Vec) (s : ℝ) (i : Idx) :
    form A (x + Pi.single i s) (x + Pi.single i s) =
      form A x x + 2*s*row A x i + s^2 := by
  have add (y z w : Vec) : form A (y + z) w = form A y w + form A z w := by
    simp [form,add_mul,sum_add_distrib]
  have at_i (y : Vec) : form A (Pi.single i s) y = s * row A y i := by
    simp [form, Pi.single_apply]
  have aux : row A (x + Pi.single i s) i = row A x i + s := by
    simp [row, Pi.single_apply, A.diag, add_mul, sum_add_distrib]
  rw [add, form_symm A x, add, at_i, at_i, aux]
  ring

private theorem minimizer (hx : x ∈ stdSimplex ℝ Idx)
    (hmin : IsMinOn (fun y => form A y y) (stdSimplex ℝ Idx) x)
    (hq : form A x x < 0) (i : Idx) : form A x x ≤ row A x i := by
  by_contra! h
  let s := (form A x x - row A x i) / (1 - form A x x)
  have hn : 0 < 1 - form A x x := by linarith
  have hs : 0 < s := div_pos (sub_pos.mpr h) hn
  have he : s * (1 - form A x x) = form A x x - row A x i :=
    div_mul_cancel₀ _ hn.ne'
  let y := x + Pi.single i s
  have hy : scale (1+s)⁻¹ y ∈ stdSimplex ℝ Idx := by
    constructor
    · intro j
      apply mul_nonneg (by positivity)
      simp only [y,Pi.add_apply,Pi.single_apply]
      exact add_nonneg (hx.1 j) (by split <;> positivity)
    · simp [scale,y,← mul_sum,sum_add_distrib,Pi.single_apply,hx.2,
        inv_mul_cancel₀ (show 1+s ≠ 0 by positivity)]
  have hw : form A x x ≤ form A (scale (1+s)⁻¹ y) (scale (1+s)⁻¹ y) := hmin hy
  rw [form_scale,← mul_inv,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hw
  unfold y at hw
  rw [perturb] at hw
  nlinarith only [hw,congrArg (fun z => s*z) he,mul_pos hs (sub_pos.mpr h)]

theorem supporting {a u : ℝ} (hu : 1 ≤ u) (ha : u ≤ a) (hc : 2*a < 1+3*u)
    (hlo : ∀ i j, i ≠ j → -a ≤ A.g i j) (hhi : ∀ i j, i ≠ j → A.g i j ≤ -u) :
    ∃ p : Vec, (∀ i, 0 < p i) ∧ (∀ i, row A p i = -1) := by
  let z : Vec := fun _ => 1/4
  have hz : z ∈ stdSimplex ℝ Idx := by constructor <;> norm_num [z, Idx]
  obtain ⟨x,hx,hm⟩ := (isCompact_stdSimplex Idx).exists_isMinOn ⟨z,hz⟩
      (f := fun x => form A x x) (by unfold form row; fun_prop)
  have hq : form A x x < 0 := by
    apply lt_of_le_of_lt (show form A x x ≤ form A z z from hm hz)
    have h (i : Idx) : z i * row A z i < 0 := by
      have hh := upper_row A hhi hz i
      unfold z at hh ⊢
      linarith
    apply sum_neg'
    exact fun i _ => (h i).le
    exact ⟨0,mem_univ _,h _⟩
  have hr := minimizer A hx hm hq
  have hp (i : Idx) : 0 < x i := by
    by_contra! h
    have e := le_antisymm h (hx.1 i)
    have hl := upper_row A hhi hx i
    rw [e] at hl
    have hsq : 1/3 ≤ ∑ j, (x j)^2 := by
      have eq := sum_nonneg (s := univ.erase i) (fun j _ => sq_nonneg (x j - 1/3))
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        ← sum_mul, sum_erase_eq_sub (mem_univ i),hx.2,e,sum_const,
        card_univ,Fintype.card_fin,Idx] at eq
      norm_num at eq
      linarith
    have hlb : ∑ j, ((1+a)*(x j)^2 - a*x j) ≤ form A x x := by
      apply sum_le_sum
      intro j _
      nlinarith only [mul_le_mul_of_nonneg_left (lower_row A hlo hx j) (hx.1 j)]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hx.2] at hlb
    linarith only [hr i,hl,hlb,hc,mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1+a by linarith)]
  have he (i : Idx) : row A x i = form A x x := by
    have heq : ∑ j, x j * (row A x j - form A x x) = 0 := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hx.2,one_mul]
      exact sub_self _
    have ht := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hp j).le (sub_nonneg.mpr (hr j)))).mp heq i (mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (hp i).ne')
  refine ⟨scale (-form A x x)⁻¹ x, fun i => mul_pos (inv_pos.mpr (neg_pos.mpr hq)) (hp i), fun i => ?_⟩
  rw [row_scale, he, inv_neg,neg_mul,inv_mul_cancel₀ hq.ne]

end CFMPA.Tilt
