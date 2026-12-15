import Lean_Code.Foundations.Annulus.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! R2. The logarithm of a disk of relative radius r < 1 is centrally
symmetric. Parametrize its translated boundary by outward normal angle.
The radius of curvature increases strictly with r. Its product with
the derivative of the support function in r is independent of angle. -/
namespace CFMP7.Descent.LogDisk
open Real Set
noncomputable section

def Good (r : ℝ) := 0 < r ∧ r < 1
def D (r a : ℝ) := √(1 - (r * sin a)^2)
def R (r a : ℝ) := r / D r a
def area (r : ℝ) := -log (1 - r^2)/2
def X (r a : ℝ) := log (D r a + r * cos a) + area r
def Y (r a : ℝ) := arcsin (r * sin a)
def support (r a : ℝ) := cos a * X r a + sin a * Y r a

variable {r s : ℝ} (a : ℝ)

theorem Good.gap (h : Good r) : 0 < 1 - r^2 := by nlinarith [h.1,h.2]

theorem Good.bound (h : Good r) : -1 < r * sin a ∧ r * sin a < 1 := by
  constructor
  · linarith [h.2,mul_le_mul_of_nonneg_left (neg_one_le_sin a) h.1.le]
  linarith [h.2,mul_le_mul_of_nonneg_left (sin_le_one a) h.1.le]

theorem Good.rad (h : Good r) : 0 < 1 - (r * sin a)^2 := by
  obtain ⟨hl,hu⟩ := h.bound a
  nlinarith

theorem Good.positive (h : Good r) : 0 < D r a := sqrt_pos.mpr (h.rad a)

theorem Good.sq (h : Good r) : D r a ^ 2 = 1 - (r * sin a)^2 :=
  sq_sqrt (h.rad a).le

theorem Good.polar (h : Good r) : D r a ^ 2 - (r * cos a)^2 = 1 - r^2 := by
  rw [h.sq]
  linarith only [congrArg (fun x => r^2*x) (sin_sq_add_cos_sq a)]

theorem Good.offset (h : Good r) : 0 < D r a + r * cos a := by
  have he := h.polar a
  nlinarith [h.gap,h.positive a]

theorem Good.curvature (h : Good r) : 0 < R r a := div_pos h.1 (h.positive a)

theorem radius_strict (hr : Good r) (hs : Good s) (h : r < s) : R r a < R s a := by
  have hd : D s a ≤ D r a := sqrt_le_sqrt (by
    simp only [mul_pow]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le h.le 2)
      (sq_nonneg _)) _)
  exact (div_lt_div_of_pos_right h (hr.positive a)).trans_le
    (div_le_div_of_nonneg_left hs.1.le (hs.positive a) hd)

theorem area_deriv (h : Good r) : HasDerivAt area (r / (1 - r^2)) r := by
  have hh := ((((hasDerivAt_id' r).pow 2).const_sub 1).log h.gap.ne').neg.div_const 2
  convert hh using 1
  simp only [Pi.pow_apply]
  ring

theorem Good.dx (h : Good r) : HasDerivAt (fun t => X t a)
    (cos a / (D r a * (1-r^2))) r := by
  have hd := ((((hasDerivAt_id' r).mul_const (sin a)).pow 2).const_sub 1).sqrt (h.rad a).ne'
  have hx := ((hd.add ((hasDerivAt_id' r).mul_const (cos a))).log (h.offset a).ne').add
    (area_deriv h)
  convert hx using 1
  change _ = ((_ / (2 * D r a) + 1 * cos a) / (D r a + r * cos a) + _)
  have hp := h.positive a
  have hg := h.gap
  have ho := h.offset a
  rw [← sub_eq_iff_eq_add, eq_div_iff ho.ne']
  norm_num
  field_simp [hp.ne',hg.ne']
  linear_combination r * sin_sq_add_cos_sq a - r * h.sq a


theorem Good.dy (h : Good r) : HasDerivAt (fun t => Y t a) (sin a / D r a) r := by
  obtain ⟨hl,hu⟩ := h.bound a
  have hh := (hasDerivAt_arcsin hl.ne' hu.ne).comp r ((hasDerivAt_id' r).mul_const (sin a))
  convert hh using 1
  simp [D,div_eq_mul_inv,mul_comm]

theorem Good.ds (h : Good r) : HasDerivAt (fun t => support t a)
    (D r a / (1 - r^2)) r := by
  have hh := ((h.dx a).const_mul (cos a)).add ((h.dy a).const_mul (sin a))
  convert hh using 1
  have hp := h.positive a
  have hg := h.gap
  field_simp
  linarith only [h.sq a,sin_sq_add_cos_sq a]

def gap (r a t : ℝ) := area t - R r a * support t a

theorem Good.dg (h : Good s) (r : ℝ) :
    HasDerivAt (LogDisk.gap r a) ((R s a - R r a) * (D s a / (1-s^2))) s := by
  convert (area_deriv h).sub ((h.ds a).const_mul (R r a)) using 1
  unfold R
  rw [sub_mul,← mul_div_assoc,div_mul_cancel₀ _ (h.positive a).ne']

private theorem gap_mvt {t : ℝ} (hs : Good s) (ht : Good t) (h : s < t) (r : ℝ) :
    ∃ c ∈ Ioo s t, gap r a t - gap r a s =
      (R c a - R r a) * (D c a / (1-c^2)) * (t-s) := by
  have good (x) (hx : x ∈ Icc s t) : Good x := ⟨hs.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
  have hc : ContinuousOn (gap r a) (Icc s t) := fun x hx =>
    ((good x hx).dg a r).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (gap r a)
    (fun x => (R x a - R r a) * (D x a / (1-x^2))) h hc
    (fun x hx => (good x (Ioo_subset_Icc_self hx)).dg a r)
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

theorem support_strict (hr : Good r) (hs : Good s) (hne : r ≠ s) :
    R r a * (support s a - support r a) < area s - area r := by
  suffices hh : gap r a r < gap r a s by unfold gap at hh; linarith
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨c,hc,he⟩ := gap_mvt a hr hs h r
    have hg : Good c := ⟨hr.1.trans hc.1,hc.2.trans hs.2⟩
    exact sub_pos.mp (he.symm ▸ mul_pos (mul_pos (sub_pos.mpr (radius_strict a hr hg hc.1))
      (div_pos (hg.positive a) hg.gap)) (sub_pos.mpr h))
  obtain ⟨c,hc,he⟩ := gap_mvt a hs hr h r
  have hg : Good c := ⟨hs.1.trans hc.1,hc.2.trans hr.2⟩
  exact sub_neg.mp (he.symm ▸ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (sub_neg.mpr (radius_strict a hg hr hc.2)) (div_pos (hg.positive a) hg.gap)) (sub_pos.mpr h))

end
end CFMP7.Descent.LogDisk
