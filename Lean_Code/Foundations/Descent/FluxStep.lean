import Lean_Code.Foundations.Descent.LineGaps

namespace CFMP7.Descent.LogDisk
open MeasureTheory Real Filter Set
open scoped Classical ENNReal NNReal
noncomputable section

variable {I : Type} [Countable I] {μ : Measure ℝ}

theorem ae_abs_sum {w : I → ℝ → ℝ} (hi : ∀ i, Integrable (w i) μ)
    (hs : Summable fun i => ∫ t, ‖w i t‖ ∂μ) :
    ∀ᵐ t ∂μ, Summable fun i => ‖w i t‖ := by
  have hm (i) : AEMeasurable (fun t => ‖w i t‖ₑ) μ := (hi i).1.enorm
  have eq (i) : (∫⁻ t, ‖w i t‖ₑ ∂μ) = ENNReal.ofReal (∫ t, ‖w i t‖ ∂μ) :=
    lintegral_coe_eq_integral (fun t => ‖w i t‖₊) (hi i).norm
  have hfin : (∫⁻ t, ∑' i, ‖w i t‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm, funext eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hfin] with t ht
  exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun i => ‖w i t‖₊)).mp ht.ne

private theorem cross_pos (f : ℝ → ℝ) (a b : ℝ) (hab : f a ≤ f b) :
    (fun y => above f y b - above f y a) = (Ico (f a) (f b)).indicator 1 := by
  ext y
  simp only [above, Set.indicator, Pi.one_apply, mem_Ico]
  split_ifs <;> first | norm_num; done | grind

private theorem cross_integral (f : ℝ → ℝ) (a b : ℝ) :
    Integrable (fun y => above f y b - above f y a) ∧
    (∫ y, above f y b - above f y a) = f b - f a ∧
    (∫ y, ‖above f y b - above f y a‖) = ‖f b - f a‖ := by
  have pos (x z : ℝ) (hx : f x ≤ f z) :
      Integrable (fun y => above f y z - above f y x) ∧
      (∫ y, above f y z - above f y x) = f z - f x ∧
      (∫ y, ‖above f y z - above f y x‖) = ‖f z - f x‖ := by
    have hh (y) : ‖above f y z - above f y x‖ = above f y z - above f y x := by
      apply Real.norm_of_nonneg
      unfold above
      split_ifs <;> grind
    simp_rw [hh]
    rw [cross_pos f x z hx,integrable_indicator_iff measurableSet_Ico,
      integral_indicator_one measurableSet_Ico,volume_real_Ico,max_eq_left (sub_nonneg.mpr hx),
      Real.norm_of_nonneg (sub_nonneg.mpr hx)]
    exact ⟨integrableOn_const (by simp),rfl,rfl⟩
  rcases le_total (f a) (f b) with h|h
  · exact pos a b h
  obtain ⟨hi,he,hn⟩ := pos b a h
  simp_rw [← neg_sub (above f _ a) (above f _ b), norm_neg]
  rw [integral_neg,he,hn,neg_sub,norm_sub_rev (f a)]
  exact ⟨hi.neg,rfl,rfl⟩

theorem Gaps.hasSum {E : Set ℝ} {l r : I → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (g : Gaps E l r) (ha : a ∈ E) (hb : b ∈ E) (hab : a ≤ b) (sub : E ⊆ Icc a b)
    (hc : ContinuousOn f E) (hn : volume (f '' E) = 0)
    (hs : Summable fun i => ‖f (r i) - f (l i)‖) :
    HasSum (fun i => f (r i) - f (l i)) (f b - f a) := by
  let w (i : I) (y : ℝ) := above f y (r i) - above f y (l i)
  have hi (i) : Integrable (w i) := (cross_integral f _ _).1
  have hw : Summable fun i => ∫ y, ‖w i y‖ := by
    simpa only [w, fun a b => (cross_integral f a b).2.2] using hs
  have hy : ∀ᵐ y ∂volume, y ∉ f '' E := by rw [ae_iff]; simpa using hn
  have he : (fun y => ∑' i, w i y) =ᵐ[volume] fun y => above f y b - above f y a := by
    filter_upwards [hy,ae_abs_sum hi hw] with y hyo hsum
    have hfin := eventually_cofinite.mp ((tendsto_order.mp
      hsum.tendsto_cofinite_zero).2 1 zero_lt_one)
    have mem (i) : i ∈ hfin.toFinset ↔ above f y (l i) ≠ above f y (r i) := by
      rw [Set.Finite.mem_toFinset,mem_setOf_eq]
      simp only [w,above]
      split_ifs <;> norm_num
    rw [tsum_eq_sum (s := hfin.toFinset) (fun i h =>
      sub_eq_zero.mpr (not_ne_iff.mp (mt (mem i).mpr h)).symm)]
    apply g.telescope ha hb hab hc hyo
    intro i
    rw [mem]
    refine ⟨fun ne => ?_,fun h => h.2.2⟩
    have hl := (g.ordered i).lt_of_ne (fun eq => ne (congrArg (above f y) eq))
    obtain ⟨hl,hr⟩ := g.endpoints i hl
    exact ⟨(sub hl).1,(sub hr).2,ne⟩
  have hh := hasSum_integral_of_summable_integral_norm hi hw
  rw [integral_congr_ae he,(cross_integral f a b).2.1] at hh
  simpa only [w,fun a b => (cross_integral f a b).2.1] using hh

def LineTrace (w : I → ℝ) (delta : ℝ) (S : Set ℝ) : Prop :=
  ∃ (E : Set ℝ) (l r : I → ℝ) (f : ℝ → ℝ) (a b : ℝ), Gaps E l r ∧
    a ∈ E ∧ b ∈ E ∧ a ≤ b ∧ E ⊆ Icc a b ∧ ContinuousOn f E ∧ f '' E ⊆ S ∧
    f b - f a = delta ∧ ∀ i, f (r i) - f (l i) = w i

theorem integrate_traces {w : I → ℝ → ℝ} {a b delta : ℝ} {S : Set (ℝ × ℝ)}
    (hab : a ≤ b) (hn : volume S = 0)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc a b),
      LineTrace (fun i => w i t) delta {y | (t,y) ∈ S})
    (hi : ∀ i, IntegrableOn (w i) (Ioc a b))
    (hs : Summable fun i => ∫ t in Ioc a b, ‖w i t‖) :
    HasSum (fun i => ∫ t in a..b, w i t) ((b-a)*delta) := by
  have hz : ∀ᵐ p ∂(volume.prod volume), p ∉ S := by
    rw [ae_iff,← Measure.volume_eq_prod]; simpa using hn
  have he : (fun t => ∑' i, w i t) =ᵐ[volume.restrict (Ioc a b)] fun _ => delta := by
    filter_upwards [hg,ae_abs_sum hi hs,ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hz)]
      with t h ht hnull
    obtain ⟨E,l,r,f,x,z,g,hx,hz,hxz,sub,hc,im,eq,hw⟩ := h
    have hfn : volume (f '' E) = 0 := by
      apply measure_mono_null im
      simpa only [not_not] using ae_iff.mp hnull
    simp_rw [← hw,← eq] at ht ⊢
    exact (g.hasSum hx hz hxz sub hc hfn ht).tsum_eq
  have hh := hasSum_integral_of_summable_integral_norm hi hs
  rw [integral_congr_ae he, setIntegral_const, volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
    smul_eq_mul] at hh
  simpa only [intervalIntegral.integral_of_le hab] using hh

def spanBound (L r : ℝ) := 2*π * (exp L * r)

variable {L M r s : ℝ} {u v : ℝ → ℝ}

theorem Good.sq_area (hr : Good r) : r^2 ≤ 2 * area r := by
  unfold area
  linarith [log_le_sub_one_of_pos hr.gap]

theorem Good.le_radius (hr : Good r) (hL : area r ≤ L) (a : ℝ) :
    R r a ≤ exp L * r := by
  have lower : exp (-L) ≤ D r a := by
    have hsq : exp (-area r)^2 = 1-r^2 := by
      rw [← exp_nat_mul,show (↑(2:ℕ):ℝ) * -area r = log (1-r^2) by
        unfold area; push_cast; ring,exp_log hr.gap]
    refine (exp_le_exp.mpr (neg_le_neg hL)).trans ?_
    nlinarith [hr.polar a, sq_nonneg (r*cos a),hr.positive a,exp_pos (-area r)]
  calc
    _ ≤ r / exp (-L) := div_le_div_of_nonneg_left hr.1.le (exp_pos _) lower
    _ = _ := by rw [exp_neg,div_inv_eq_mul,mul_comm]

private theorem span_aux {f g : ℝ → ℝ} (hr : Good r) (hL : area r ≤ L)
    (hp : ∀ a (k : ℤ), f (a - k • (2*π)) = f a) (hd : ∀ a, HasDerivAt f (g a) a)
    (hb : ∀ a, |g a| ≤ R r a) (a b : ℝ) : |f a - f b| ≤ spanBound L r := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos a b
  let z := a - k • (2*π)
  have hz : z ∈ Ico b (b+2*π) := hk
  rw [← hp a k]
  change |f z - f b| ≤ _
  rcases hz.1.eq_or_lt with eq|lt
  · rw [eq,sub_self,abs_zero]
    exact (mul_pos two_pi_pos (mul_pos (exp_pos _) hr.1)).le
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope f g lt
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [← (eq_div_iff (sub_pos.mpr lt).ne').mp he,abs_mul,abs_of_pos (sub_pos.mpr lt),
    mul_comm,spanBound]
  exact mul_le_mul (by linarith [hz.2] : z-b ≤ 2*π) ((hb t).trans (hr.le_radius hL t))
    (abs_nonneg _) two_pi_pos.le

theorem Good.spanX (hr : Good r) (hL : area r ≤ L) (a b : ℝ) :
    |X r a - X r b| ≤ spanBound L r := by
  refine span_aux hr hL (fun a k => ?_) (fun a => hr.dX a) (fun t => ?_) a b
  · simp [X,D,zsmul_eq_mul,sin_sub_int_mul_two_pi,cos_sub_int_mul_two_pi]
  rw [abs_mul,abs_neg,abs_of_pos (hr.curvature t)]
  exact mul_le_of_le_one_right (hr.curvature t).le (abs_sin_le_one _)

theorem Good.spanY (hr : Good r) (hL : area r ≤ L) (a b : ℝ) :
    |Y r a - Y r b| ≤ spanBound L r := by
  refine span_aux hr hL (fun a k => ?_) (fun a => hr.dY a) (fun t => ?_) a b
  · simp [Y,zsmul_eq_mul,sin_sub_int_mul_two_pi]
  rw [abs_mul,abs_of_pos (hr.curvature t)]
  exact mul_le_of_le_one_right (hr.curvature t).le (abs_cos_le_one _)

theorem Image.oscillation (h : Image r s u v) (hr : area r ≤ L) (hs : area s ≤ M)
    (a b : ℝ) : |u a - u b| ≤ spanBound L r + spanBound M s ∧
    |v a - v b| ≤ spanBound L r + spanBound M s := by
  obtain ⟨x,y,hxy⟩ := h.image
  obtain ⟨p,hp,hp'⟩ := hxy a
  obtain ⟨q,hq,hq'⟩ := hxy b
  rw [hp,hq,hp',hq']
  constructor
  · rw [show x + X s p - X r a - (x + X s q - X r b) =
      (X r b - X r a) + (X s p - X s q) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h.src.spanX hr b a) (h.dst.spanX hs p q))
  rw [show y + Y s p - Y r a - (y + Y s q - Y r b) =
      (Y r b - Y r a) + (Y s p - Y s q) by ring]
  exact (abs_add_le _ _).trans (add_le_add (h.src.spanY hr b a) (h.dst.spanY hs p q))

variable {c d : I → ℂ} {rad rad' : I → ℝ}

theorem Carpet.area_le (hc : Carpet L c rad) (i) : area (ratio c rad i) ≤ L := by
  rw [← hc.sum.tsum_eq]
  exact hc.sum.summable.le_tsum i (fun j _ => by
    linarith [(hc.good j).sq_area,sq_nonneg (ratio c rad j)])

theorem Carpet.square_sum (hc : Carpet L c rad) :
    Summable fun i => spanBound L (ratio c rad i)^2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => ?_) ((hc.sum.summable.mul_left 2).mul_left ((2*π*exp L)^2))
  unfold spanBound
  convert mul_le_mul_of_nonneg_left (hc.good i).sq_area (sq_nonneg (2*π*exp L)) using 1
  ring

theorem Carpet.mixed_sum (hc : Carpet L c rad) (hd : Carpet M d rad') :
    Summable fun i => spanBound L (ratio c rad i) *
      (spanBound L (ratio c rad i) + spanBound M (ratio d rad' i)) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    ((hc.square_sum.mul_left 2).add hd.square_sum)
  · have hp := (hc.good i).1
    have hq := (hd.good i).1
    unfold spanBound
    positivity
  nlinarith [sq_nonneg (spanBound L (ratio c rad i) - spanBound M (ratio d rad' i)),
    sq_nonneg (spanBound L (ratio c rad i) + spanBound M (ratio d rad' i))]

end
end CFMP7.Descent.LogDisk
