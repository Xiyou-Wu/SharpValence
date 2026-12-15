import Lean_Code.Proofs.AnnulusCost

/-! R2 1563–1605. The half-angle change of variables, its derivative,
the unique maximizer and a bound for displacement from a rational test point. -/
noncomputable section
namespace CFMPA.Annulus.HalfAngle
open Real Set CFMPA.Quant CFMP7.Annulus

def F (a b t : ℝ) := 2*(a*logRatio t + b*arctan t - logRatio (t^2))
def p (a b t : ℝ) := a+b-2*t+(a-b)*t^2

variable {a b x y t : ℝ}

theorem logRatio_eq (h : t ∈ Ico 0 1) :
    2*logRatio t = log ((1+t)/(1-t)) := by
  obtain ⟨hl,hu⟩ := h
  rw [logRatio,log_div (by linarith) (by linarith)]
  ring

theorem inverse {z : ℝ} (hz : 0 ≤ z) :
    tanh (z/2) ∈ Ico 0 1 ∧ 2*logRatio (tanh (z/2)) = z := by
  have he : tanh (z/2) = (exp z-1)/(exp z+1) := by
    have e : exp z = exp (z/2) * exp (z/2) := by rw [← exp_add,add_halves]
    rw [tanh_eq,exp_neg,e]
    field_simp
  have ht : tanh (z/2) ∈ Ico 0 1 := by
    refine ⟨?_,tanh_lt_one _⟩
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hz)) (by positivity)
  refine ⟨ht,?_⟩
  have e : (1+tanh (z/2))/(1-tanh (z/2)) = exp z := by
    rw [div_eq_iff (sub_pos.mpr ht.2).ne',he]
    field_simp
    ring
  rw [logRatio_eq ht,e,log_exp]

theorem half (h : t ∈ Ico 0 1) :
    arctan (sinh (2*logRatio t)) = 2*arctan t ∧
    log (cosh (2*logRatio t)) = 2*logRatio (t^2) := by
  have hs : t^2 < 1 := by nlinarith [h.1,h.2]
  have h1 := sub_pos.mpr h.2
  have h2 : 0 < 1+t := by linarith [h.1]
  have e : exp (2*logRatio t) = (1+t)/(1-t) := by
    rw [logRatio_eq h,exp_log (by positivity)]
  have he : 1-t*t = (1-t)*(1+t) := by ring
  constructor
  · rw [two_mul (arctan t),arctan_add (by nlinarith),sinh_eq,exp_neg,e,he]
    congr 1
    field_simp
    ring
  rw [cosh_eq,exp_neg,e,logRatio_eq ⟨sq_nonneg _,hs⟩,sq,he]
  congr 1
  field_simp
  ring

theorem benefit_eq (a b : ℝ) (h : t ∈ Ico 0 1) : benefit a b (2*logRatio t) = F a b t := by
  rw [benefit,(half h).1,(half h).2,F]
  ring

theorem derivative (a b : ℝ) (h : t ∈ Ico 0 1) :
    HasDerivAt (F a b) (2*p a b t / (1-t^4)) t := by
  have hs : t^2 < 1 := by nlinarith [h.1,h.2]
  have hd := sub_pos.mpr hs
  have ht := (logRatio_deriv (sq_nonneg t) hs).comp (h := fun y : ℝ => y^2) t (hasDerivAt_pow 2 t)
  convert ((((logRatio_deriv h.1 h.2).const_mul a).add
    ((hasDerivAt_arctan t).const_mul b)).sub ht).const_mul 2 using 1
  unfold p
  rw [show 1-t^4 = (1-t^2)*(1+t^2) by ring,show 1-(t^2)^2 = (1-t^2)*(1+t^2) by ring]
  field_simp
  ring

theorem p_deriv (a b t : ℝ) : HasDerivAt (p a b) (-2+2*(a-b)*t) t := by
  convert (((hasDerivAt_id' t).const_mul 2).const_sub (a+b)).add
    ((hasDerivAt_pow 2 t).const_mul (a-b)) using 1
  ring

theorem fall (hab : a-b ≤ 1/2) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) :
    p a b y + (y-x) ≤ p a b x := by
  have hh : (a-b)*(x+y) ≤ 1 := by
    nlinarith [hx.1,hx.2,hy.1,hy.2]
  unfold p
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hh)]

theorem fall_strict (hab : a-b ≤ 1/2) : StrictAntiOn (p a b) (Icc 0 1) := by
  intro x hx y hy hxy
  linarith only [fall hab hx hy hxy.le,hxy]

theorem root_unique (ha : a < 1) (hb : 0 < a+b) (hab : a-b ≤ 1/2) :
    ∃! t, t ∈ Ioo 0 1 ∧ p a b t = 0 := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' (f:=p a b) zero_le_one
    (by unfold p; fun_prop) (show (0:ℝ) ∈ Ioo (p a b 1) (p a b 0) by
      unfold p; constructor <;> linarith)
  exact ⟨t,⟨ht,he⟩,fun y ⟨hy,h⟩ =>
    (fall_strict hab).injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self ht) (h.trans he.symm)⟩

theorem denom (h : t ∈ Ico 0 1) : 0 < 1-t^4 :=
  sub_pos.mpr (pow_lt_one₀ h.1 h.2 (by decide))

theorem global (hab : a-b ≤ 1/2) (ht : t ∈ Ioo 0 1) (he : p a b t = 0)
    (hx : x ∈ Ico 0 1) : F a b x ≤ F a b t := by
  rcases le_total x t with h|h
  · refine increase h fun y hy => ?_
    have hy' : y ∈ Ico 0 1 := ⟨hx.1.trans hy.1,hy.2.trans_lt ht.2⟩
    have hm := (fall_strict hab).antitoneOn (Ico_subset_Icc_self hy') (Ioo_subset_Icc_self ht) hy.2
    exact ⟨_,derivative a b hy',div_nonneg (by linarith) (denom hy').le⟩
  apply neg_le_neg_iff.mp
  refine increase h (f:=fun y => -F a b y) fun y hy => ?_
  have hy' : y ∈ Ico 0 1 := ⟨ht.1.le.trans hy.1,hy.2.trans_lt hx.2⟩
  have hm := (fall_strict hab).antitoneOn (Ioo_subset_Icc_self ht) (Ico_subset_Icc_self hy') hy.1
  exact ⟨_,(derivative a b hy').neg,neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (denom hy').le)⟩

theorem maximum (ha : a < 1) (hab : a-b ≤ 1/2) (ht : t ∈ Ioo 0 1) (he : p a b t = 0) :
    G a b = F a b t := by
  apply le_antisymm
  · apply G_le
    intro x hx
    obtain ⟨hu,hh⟩ := inverse hx
    have e := benefit_eq a b hu
    rw [hh] at e
    rw [e]
    exact global hab ht he hu
  rw [← benefit_eq _ _ (Ioo_subset_Ico_self ht)]
  apply le_G ha.le b
  rw [logRatio_eq (Ioo_subset_Ico_self ht)]
  exact log_nonneg ((one_le_div (sub_pos.mpr ht.2)).mpr (by linarith [ht.1]))

end CFMPA.Annulus.HalfAngle

