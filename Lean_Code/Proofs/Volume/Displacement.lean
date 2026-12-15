import Lean_Code.Proofs.Volume.HalfAngle

/-! R2 1591–1629. A rational displacement bound and control of the
degree-nine tails using CFMP7's odd partial sums. -/
noncomputable section
namespace CFMPA.Annulus.HalfAngle
open Real Set CFMPA.Quant CFMP7.Annulus

variable {a b x y t : ℝ}

theorem close (hab : a-b ≤ 1/2) (ht : t ∈ Ioo 0 1) (he : p a b t = 0)
    (hx : x ∈ Ico 0 1) : |t-x| ≤ |p a b x| := by
  rcases le_total x t with h|h
  · have := fall hab (Ico_subset_Icc_self hx) (Ioo_subset_Icc_self ht) h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [le_abs_self (p a b x)]
  have := fall hab (Ioo_subset_Icc_self ht) (Ico_subset_Icc_self hx) h
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith [neg_le_abs (p a b x)]

theorem displacement (ha : a < 1) (hb : 0 < a+b) (hab : a-b ≤ 1/2)
    (hx : x ∈ Icc 0 0.359) (hg : |p a b x| < 0.001) :
    G a b ≤ F a b x + 0.000002/(1-0.36^4) ∧ G a b < F a b x + 0.000003 := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root_unique ha hb hab
  rw [maximum ha hab ht he]
  suffices hi : F a b t ≤ F a b x + 0.000002/(1-0.36^4) from
    ⟨hi,hi.trans_lt (add_lt_add_right (by norm_num) _)⟩
  have hx' : x ∈ Ico 0 1 := ⟨hx.1,by linarith [hx.2]⟩
  obtain ⟨hl,hu⟩ := abs_lt.mp ((close hab ht he hx').trans_lt hg)
  let c : ℝ := 0.002/(1-0.36^4)
  have hc : 0 < c := by norm_num [c]
  have hc' : c * (1-0.36^4) = 0.002 := by norm_num [c]
  have H (y) (hy : y ∈ Icc (0:ℝ) 0.36) : 0.002 ≤ c * (1-y^4) := by
    rw [← hc']
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hy.1 hy.2 4) _) hc.le
  rw [show (0.000002:ℝ)/(1-0.36^4) = c*0.001 by norm_num [c]]
  rcases le_total x t with h|h
  · have m := increase h (f:=fun y => c*y - F a b y) (by
      intro y hy
      have hy' : y ∈ Ico 0 1 := ⟨hx.1.trans hy.1,hy.2.trans_lt ht.2⟩
      have hp := (fall_strict hab).antitoneOn (Ico_subset_Icc_self hx') (Ico_subset_Icc_self hy') hy.1
      refine ⟨_,((hasDerivAt_id' y).const_mul c).sub (derivative a b hy'),sub_nonneg.mpr ?_⟩
      rw [mul_one,div_le_iff₀ (denom hy')]
      exact le_trans (by linarith [(abs_lt.mp hg).2]) (H y ⟨hy'.1,by linarith [hy.2,hx.2]⟩))
    dsimp only at m
    linear_combination m + mul_lt_mul_of_pos_left hu hc
  have m := increase h (f:=fun y => c*y + F a b y) (by
    intro y hy
    have hy' : y ∈ Ico 0 1 := ⟨ht.1.le.trans hy.1,hy.2.trans_lt hx'.2⟩
    have hp := (fall_strict hab).antitoneOn (Ico_subset_Icc_self hy') (Ico_subset_Icc_self hx') hy.2
    refine ⟨_,((hasDerivAt_id' y).const_mul c).add (derivative a b hy'),?_⟩
    rw [mul_one,← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ (denom hy')]
    linear_combination 2*(abs_lt.mp hg).1 + 2*hp + H y ⟨hy'.1,by linarith [hy.2,hx.2]⟩)
  dsimp only at m
  linear_combination m + mul_lt_mul_of_pos_left hl hc

def Q₁ (a b x : ℝ) := 2*(a+b)*x*(1+x^4/5)
def Q₂ (a b x : ℝ) := 2*(a-b)*x^3*(1/3+x^4/7)
def Q₃ (x : ℝ) := -2*x^2*(1+x^4/3)
def Q₄ (a b x : ℝ) := 2*(a+|b|)*x^9/(9*(1-x^2))

theorem four (ha : 0 ≤ a) (b : ℝ) (hx : x ∈ Ico 0 1) :
    F a b x ≤ Q₁ a b x + Q₂ a b x + Q₃ x + Q₄ a b x := by
  have hx' : x^2 < 1 := pow_lt_one₀ hx.1 hx.2 (by decide)
  have H := (logRatio_bounds hx.1 hx.2 4).2
  have J := (logRatio_bounds (sq_nonneg x) hx' 2).1
  have hb : b*arctan x ≤ b*oddSum (-1) x 4 + |b| *(x^9/(9*(1-x^2))) := by
    have hn := sub_pos.mpr hx'
    have h₀ := hx.1
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h,← mul_add]
      apply mul_le_mul_of_nonneg_left _ h
      refine (atan_above hx.1 5 (by decide)).trans ?_
      rw [show oddSum (-1) x 5 = oddSum (-1) x 4 + x^9/9 by norm_num [oddSum]]
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg x])
    exact (mul_le_mul_of_nonpos_left (atan_below hx.1 4 (by decide)) h).trans
      (le_add_of_nonneg_right (by positivity))
  have h := add_le_add (mul_le_mul_of_nonneg_left H ha) hb
  norm_num [oddSum] at h J
  unfold F Q₁ Q₂ Q₃ Q₄
  simp only [div_eq_mul_inv] at h J ⊢
  linear_combination 2*h + 2*J

end CFMPA.Annulus.HalfAngle

