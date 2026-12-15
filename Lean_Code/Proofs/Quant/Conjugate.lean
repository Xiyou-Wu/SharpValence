import Lean_Code.Foundations.Annulus.Series

/-! R2 §6, lines 1210,1556–1635. Use z = exp h and a rational bracket for
the unique maximum instead of rounding its displacement. -/
namespace CFMPA.Quant
open Real Set CFMP7.Annulus
noncomputable section

def benefit (a b h : ℝ) := a*h + b*arctan (sinh h) - log (cosh h)
def G (a b : ℝ) := sSup (benefit a b '' Ici 0)
private def fy (a b z : ℝ) :=
  a*log z + b*arctan ((z-z⁻¹)/2) - log ((z+z⁻¹)/2)
private def poly (a b z : ℝ) := (a-1)*z^2 + 2*b*z + a+1

private theorem dy (a b : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fy a b) (poly a b z / (z*(1+z^2))) z := by
  have hi := (hasDerivAt_id' z).inv hz.ne'
  have hc := (((hasDerivAt_id' z).add hi).div_const 2).log
    (by simp only [Pi.add_apply, Pi.inv_apply]; positivity)
  have hs := ((((hasDerivAt_id' z).sub hi).div_const 2).arctan).const_mul b
  convert (((hasDerivAt_log hz.ne').const_mul a).add hs).sub hc using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.inv_apply,poly]
  field_simp
  ring

private theorem dec {a b x y : ℝ} (ha : a ≤ 1) (hab : a+b ≤ 1)
    (hx : 1 ≤ x) (hxy : x ≤ y) : poly a b y ≤ poly a b x := by
  have hk : (a-1)*(x+y)+2*b ≤ 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha)
      (show 0 ≤ x+y-2 by linarith)]
  unfold poly
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) hk]

private theorem bracket {a b l u c : ℝ} (ha : a ≤ 1) (hab : a+b ≤ 1)
    (hl : 1 ≤ l) (hlu : l ≤ u)
    (pl : 0 ≤ poly a b l) (pu : poly a b u ≤ 0)
    (hb : ∀ z ∈ Icc l u, fy a b z ≤ c) {h : ℝ} (hh : 0 ≤ h) :
    benefit a b h ≤ c := by
  have ze : 1 ≤ exp h := Real.one_le_exp_iff.mpr hh
  have eq : benefit a b h = fy a b (exp h) := by
    unfold benefit fy
    rw [log_exp, ← exp_neg, ← sinh_eq, ← cosh_eq]
  rw [eq]
  rcases le_total (exp h) l with he|he
  · refine le_trans (increase he ?_) (hb l (left_mem_Icc.mpr hlu))
    intro z hz
    have hz1 := ze.trans hz.1
    have hz0 : 0 < z := by linarith
    exact ⟨_,dy a b hz0,div_nonneg (pl.trans (dec ha hab hz1 hz.2)) (by positivity)⟩
  rcases le_total (exp h) u with hu|hu
  · exact hb _ ⟨he,hu⟩
  · apply le_trans _ (hb u (right_mem_Icc.mpr hlu))
    apply neg_le_neg_iff.mp
    apply increase hu (f := fun z => -fy a b z)
    intro z hz
    have hz1 := (hl.trans hlu).trans hz.1
    have hz0 : 0 < z := by linarith
    exact ⟨_,(dy a b hz0).neg,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      ((dec ha hab (hl.trans hlu) hz.1).trans pu) (by positivity))⟩

private theorem ranges {l z u : ℝ} (hl : 1 ≤ l) (hz : z ∈ Icc l u) :
    log z ≤ log u ∧
    log ((l+u⁻¹)/2) ≤ log ((z+z⁻¹)/2) ∧
    arctan ((l-l⁻¹)/2) ≤ arctan ((z-z⁻¹)/2) ∧
    arctan ((z-z⁻¹)/2) ≤ arctan ((u-u⁻¹)/2) := by
  obtain ⟨h1,h2⟩ := hz
  have hl' : 0 < l := by linarith
  have hz' : 0 < z := hl'.trans_le h1
  have hu' : 0 < u := hz'.trans_le h2
  have i1 := one_div_le_one_div_of_le hl' h1
  have i2 := one_div_le_one_div_of_le hz' h2
  simp only [one_div] at i1 i2
  exact ⟨log_le_log hz' h2,log_le_log (by positivity) (by linarith),
    arctan_mono (by linarith),arctan_mono (by linarith)⟩

set_option maxHeartbeats 800000 in
theorem endpoint_bound {h : ℝ} (hh : 0 ≤ h) :
    benefit 0.1 0.68 h ≤ 0.2848 := by
  refine bracket (l := 2.094617) (u := 2.094618) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [poly]) (by norm_num [poly]) ?_ hh
  intro z hz
  obtain ⟨h1,h2,_,h3⟩ := ranges (by norm_num) hz
  have e1 : log 2.094618 ≤ 0.739372 := by
    refine le_trans (log_bounds _ (by norm_num) 6).2 ?_
    norm_num [oddSum]
  have e2 : 0.251547 ≤ log ((2.094617+(2.094618:ℝ)⁻¹)/2) := by
    refine le_trans ?_ (log_bounds _ (by norm_num) 4).1
    norm_num [oddSum]
  have e3 : arctan ((2.094618-(2.094618:ℝ)⁻¹)/2) ≤ 0.679967 := by
    have h4 := arctan_mono (show (2.094618-(2.094618:ℝ)⁻¹)/2 ≤
        (1+ -0.105825)/(1-(1:ℝ)* -0.105825) by norm_num)
    rw [← arctan_add (by norm_num), arctan_one, arctan_neg] at h4
    have h5 : 0.105432 ≤ arctan 0.105825 := by
      refine le_trans ?_ (atan_below (by norm_num) 4 (by decide))
      norm_num [oddSum]
    linarith only [h4,h5,pi_lt_d20]
  unfold fy
  linarith only [h1,h2,h3,e1,e2,e3]

set_option maxHeartbeats 600000 in
theorem flank_bound {h : ℝ} (hh : 0 ≤ h) :
    benefit 0.366612 (-0.028) h ≤ 0.0587 := by
  refine bracket (l := 1.425343) (u := 1.425344) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [poly]) (by norm_num [poly]) ?_ hh
  intro z hz
  obtain ⟨h1,h2,h3,_⟩ := ranges (by norm_num) hz
  have e1 : log 1.425344 ≤ 0.354414 := by
    refine le_trans (log_bounds _ (by norm_num) 4).2 ?_
    norm_num [oddSum]
  have e2 : 0.061530 ≤ log ((1.425343+(1.425344:ℝ)⁻¹)/2) := by
    refine le_trans ?_ (log_bounds _ (by norm_num) 3).1
    norm_num [oddSum]
  have e3 : 0.3472 ≤ arctan ((1.425343-(1.425343:ℝ)⁻¹)/2) := by
    refine le_trans ?_ (atan_below (by norm_num) 6 (by decide))
    norm_num [oddSum]
  unfold fy
  linarith only [h1,h2,h3,e1,e2,e3]

set_option maxHeartbeats 600000 in
theorem middle_bound {h : ℝ} (hh : 0 ≤ h) :
    benefit 0.373224 (-0.056) h ≤ 0.0516 := by
  refine bracket (l := 1.393527) (u := 1.393528) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [poly]) (by norm_num [poly]) ?_ hh
  intro z hz
  obtain ⟨h1,h2,h3,_⟩ := ranges (by norm_num) hz
  have e1 : log 1.393528 ≤ 0.331840 := by
    refine le_trans (log_bounds _ (by norm_num) 4).2 ?_
    norm_num [oddSum]
  have e2 : 0.054075 ≤ log ((1.393527+(1.393528:ℝ)⁻¹)/2) := by
    refine le_trans ?_ (log_bounds _ (by norm_num) 3).1
    norm_num [oddSum]
  have e3 : 0.3259 ≤ arctan ((1.393527-(1.393527:ℝ)⁻¹)/2) := by
    refine le_trans ?_ (atan_below (by norm_num) 6 (by decide))
    norm_num [oddSum]
  unfold fy
  linarith only [h1,h2,h3,e1,e2,e3]

theorem G_le {a b c : ℝ} (h : ∀ {x : ℝ}, 0 ≤ x → benefit a b x ≤ c) :
    G a b ≤ c := by
  unfold G
  refine csSup_le ⟨_,0,mem_Ici.mpr le_rfl,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  exact h hx

theorem G_bounds : G 0.1 0.68 ≤ 0.2848 ∧ G 0.366612 (-0.028) ≤ 0.0587 ∧
    G 0.373224 (-0.056) ≤ 0.0516 :=
  ⟨G_le endpoint_bound, G_le flank_bound, G_le middle_bound⟩

end
end CFMPA.Quant
