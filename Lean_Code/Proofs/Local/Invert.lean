import Lean_Code.Proofs.Local.Average

noncomputable section
namespace CFMPA.Local
open CFMPA.Global CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Cell Real

private theorem inv_error {x y δ : ℝ} (hx : 0 < x) 
    (hδ : δ ≤ 1/2) (h : |y/x-1| ≤ δ) :
    |x^2-y^2| ≤ x^2 * (5/2 * δ) ∧ |x/y - 1 + (y/x-1)| ≤ 2*δ^2 := by
  let w := y/x-1
  have he : x * (1+w) = y := by unfold w; field_simp; ring
  have hw : |w| ≤ δ := h
  have hb := abs_le.mp hw
  have hpos : 1/2 ≤ 1+w := by linarith
  constructor
  · have h2 : |2+w| ≤ 5/2 := abs_le.mpr (by constructor <;> linarith)
    rw [show x^2-y^2 = -(x^2 * ((2+w)*w)) by rw [← he]; ring, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg x), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 hw (abs_nonneg _) (by norm_num)) (sq_nonneg _)
  · change |x/y - 1 + w| ≤ _
    have hi : x/y - 1 + w = w^2/(1+w) := by
      rw [← he]; field_simp; ring
    rw [hi, abs_div, abs_of_nonneg (sq_nonneg w), abs_of_pos (by linarith : 0 < 1+w)]
    apply (div_le_iff₀ (by linarith : 0 < 1+w)).mpr
    have hw2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at hw2
    nlinarith only [hw2, mul_le_mul_of_nonneg_left hpos (sq_nonneg δ)]

variable {T : Type} [Fintype T] (P : Pairing T)

theorem average_expansion {L : Edge P → ℝ} {D : ℝ}
    (ht : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2 * π)
    (h : ∀ t i, let x := pull P L t
      let y := fun j => (x (Slot.perm (Flags.pick i) j))^2
      |angle x i / x i - (1 - y 0/24 + (y 5 - (y 1+y 2+y 3+y 4))/8)| ≤ D)
    (e : Edge P) :
    |ell P e / L e - 1 + correction P L e| ≤ D := by
  classical
  let f := fun s => dihedral P (Real.cosh ∘ L) s / L e -
    (1 - (L e)^2 / 24) + adjacentDiff P L s / 8
  have hf : |mean P f e| ≤ D := by
    apply mean_abs_le
    rintro ⟨t,i⟩ hs
    have he : read P (t,i) = e := (Finset.mem_filter.mp hs).2
    have hh := h t i
    have h0 : ∀ j, Slot.perm (Flags.pick j) 0 = j := by decide
    simp only [f, adjacentDiff, localSix, ← local_angle, ← he]
    simp only [h0] at hh
    unfold pull at hh ⊢
    convert hh using 2
    ring
  have heq : mean P f e = ell P e / L e - 1 + correction P L e := by
    simp only [mean, f, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, ht, ell, correction, degree]
    have hn : (↑(slots P e).card : ℝ) ≠ 0 := (deg_pos P e).ne'
    field_simp
    ring
  exact heq ▸ hf

theorem invert {L : Edge P → ℝ} {B r : ℝ}
    (hp : ∀ i, 0 < L i) (hl : ∀ i, L i ≤ r)
    (hr : 0 < r) (hs : r ≤ 1/2) (hb : B*r^2 ≤ 1)
    (h : ∀ e, |ell P e / L e - 1 + correction P L e| ≤ B*r^4) (e : Edge P) :
    |L e / ell P e - (1 + correction P (ell P) e)| ≤ (B+13)*r^4 := by
  have hδ : 2*r^2 ≤ 1/2 := by nlinarith
  have he (i) : |ell P i / L i - 1| ≤ 2*r^2 := by
    have hb' : B * r^4 ≤ r^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg r)]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (h i),abs_le.mp (correction_bound P hp hl i),hb']
  have hi (i) := inv_error (hp i) hδ (he i)
  have hc : |correction P L e - correction P (ell P) e| ≤ 5*r^4 := by
    apply correction_lipschitz
    intro i
    apply (hi i).1.trans
    have h2 := pow_le_pow_left₀ (hp i).le (hl i) 2
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hc, abs_le.mp (hi e).2, abs_le.mp (h e)]

/-- The constants precede the choice of triangulation, including its type. -/
theorem uniform_radius (h : LocalExpansion) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (Q : Pairing U) (L : Edge Q → ℝ) (r : ℝ),
      0 < r → r ≤ ρ → (∀ i, 0 < L i) → (∀ i, L i ≤ r) →
      (∀ e, (∑ s ∈ slots Q e, dihedral Q (Real.cosh ∘ L) s) = 2 * π) →
      ∀ e, |L e / ell Q e - (1 + correction Q (ell Q) e)| ≤ C*r^4 := by
  obtain ⟨ρ,B,hρ,hB,hloc⟩ := h
  refine ⟨min ρ (min (1/2) (1/B)), B+13, by positivity, by positivity, ?_⟩
  intro U inst Q L r hr hs hp hl ht
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hs
  obtain ⟨hs₃,hs₄⟩ := le_min_iff.mp hs₂
  have hb : B*r^2 ≤ 1 := by
    have hbr := (le_div_iff₀ hB).mp hs₄
    nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) hB.le]
  exact invert Q hp hl hr hs₃ hb
    (average_expansion Q ht (fun t => hloc _ r hr hs₁ (fun i => hp _) (fun i => hl _)))

end CFMPA.Local
