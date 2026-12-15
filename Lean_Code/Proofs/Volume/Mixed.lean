import Lean_Code.Proofs.Volume.Det

/-! Endpoint mixed-derivative estimates of R2 §10 for the explicit
inverse-Gram expressions. No differentiation of hyperbolic volume is assumed here. -/
noncomputable section
namespace CFMPA.Volume
open Real

private def J (a p q : ℝ) := 1+a+2*p+(1-a)*q

private theorem g_lower {a : ℝ} (ha : 28/45 ≤ a) (hA : a ≤ 1) :
    (21/100)^2 ≤ a / (1+a)^2 * ((2*a)^2 / ((1+a)*(1+a)*J a a a)) := by
  have ha₀ : 0 < a := by linarith
  have hj : 0 < J a a a := by unfold J; have := sub_nonneg.mpr hA; positivity
  let t := a-28/45
  have ht : 0 ≤ t := sub_nonneg.mpr ha
  have ht' : 0 ≤ 1-t := by unfold t; linarith
  have hs : 0 ≤ 150461765671/922640625 + 100367598464/6834375*t + 1074415909/30375*t^2 +
      (39420952/2025-34349/15 : ℝ)*t^3 + 34349/15*t^3*(1-t) + 8232/5*t^5 + 441*t^6 := by
    have hc : (0:ℝ) ≤ 39420952/2025-34349/15 := by norm_num
    positivity
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  unfold J
  unfold t at hs
  linarith only [hs]

private theorem ratio_p {a p q : ℝ} (ha : 0 < a) (hp : a ≤ p) (hq : a ≤ q)
    (hQ : q ≤ 1) :
    (a+q)^2 * J a p q ≤ (p+q)^2 * J a a q := by
  have h₀ : 0 < q := ha.trans_le hq
  have h₁ : 0 ≤ J a a q - (a+q) := by unfold J; nlinarith
  have h₂ : 0 ≤ p-a := sub_nonneg.mpr hp
  have h₃ : 0 ≤ (p-a)*((p+a+2*q)*(J a a q - (a+q)) + (p-a)*(a+q)) := by
    have := ha.trans_le hp
    positivity
  unfold J at *
  linarith only [h₃]

private theorem ratio_q {a q : ℝ} (ha : 0 < a) (hA : a ≤ 1) (hq : a ≤ q) :
    (2*a)^2 * ((1+q)*J a a q) ≤ (a+q)^2 * ((1+a)*J a a a) := by
  have h₁ : 0 ≤ 1 + 3*a - a^2 + a^3 := by nlinarith [show 0 < a^3 by positivity]
  have h₂ : 0 ≤ 1+5*a-a^2+3*a^3 := by nlinarith [show 0 < a^3 by positivity]
  have h₃ := sub_nonneg.mpr hq
  have h₄ : 0 ≤ 4*a*(q-a)*(1+3*a-a^2+a^3)+(q-a)^2*(1+5*a-a^2+3*a^3) := by positivity
  unfold J
  linarith only [h₄]

private theorem ratio {a p q : ℝ} (ha : 0 < a) (hp : a ≤ p) (hq : a ≤ q)
    (hQ : q ≤ 1) :
    (2*a)^2 / ((1+a)*(1+a)*J a a a) ≤ (p+q)^2 / ((1+a)*(1+q)*J a p q) := by
  have hp₀ := ha.trans_le hp
  have hq₀ := ha.trans_le hq
  have hA := hq.trans hQ
  have h₀ := sub_nonneg.mpr hA
  have j₁ : 0 < J a a a := by unfold J; positivity
  have j₂ : 0 < J a a q := by unfold J; positivity
  have j₃ : 0 < J a p q := by unfold J; positivity
  calc
    _ ≤ (a+q)^2 / ((1+a)*(1+q)*J a a q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (ratio_q ha hA hq) (by positivity : 0 ≤ 1+a)]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (ratio_p ha hp hq hQ)
        (by positivity : 0 ≤ (1+a)*(1+q))]

theorem mixed_adjacent {a b u v p q : ℝ} (ha : 28/45 ≤ a) (hb : a ≤ b) (hu : a ≤ u)
    (hv : a ≤ v) (hp : a ≤ p) (hq : a ≤ q) (hB : b ≤ 1) (hU : u ≤ 1)
    (hV : v ≤ 1) (hP : p ≤ 1) (hQ : q ≤ 1) :
    21/100 ≤ √(a*b) / √(detC a b u v p q) * cof a b u v p q := by
  have ha₀ : 0 < a := by linarith
  have hb₀ := ha₀.trans_le hb
  have hu₀ := ha₀.trans_le hu
  have hv₀ := ha₀.trans_le hv
  have hp₀ := ha₀.trans_le hp
  have hq₀ := ha₀.trans_le hq
  have hA := hb.trans hB
  have hd := detC_floor ha le_rfl hb hu hv hp hq hA hB hU
  have hd₀ := hd.1.trans_le hd.2
  have hd₁ := detC_upper (a:=a) (b:=b) (u:=u) (v:=v) (p:=p) (q:=q)
    ⟨ha₀.le,hA⟩ ⟨hb₀.le,hB⟩ ⟨hu₀.le,hU⟩ ⟨hv₀.le,hV⟩ ⟨hp₀.le,hP⟩ ⟨hq₀.le,hQ⟩
  have hs : a/(1+a)^2 ≤ a*b/(a+b)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk : 0 ≤ b-a^2 := by nlinarith
    linarith only [mul_nonneg (mul_nonneg ha₀.le (sub_nonneg.mpr hB)) hk]
  have hr := (ratio ha₀ hp hq hQ).trans (div_le_div_of_nonneg_left (sq_nonneg _) hd₀ hd₁)
  have hc := cof_lower ha (ha.trans hb) (ha.trans hu) hA hB hU hv₀.le hp₀.le hq₀.le
  have hc₀ : 0 ≤ (p+q)/(a+b) := by positivity
  have hc₁ := hc₀.trans hc
  have hg : (21/100)^2 ≤ (√(a*b) / √(detC a b u v p q) * cof a b u v p q)^2 := by
    rw [mul_pow, div_pow (√(a*b)), Real.sq_sqrt (by positivity : 0 ≤ a*b), Real.sq_sqrt hd₀.le]
    calc
      _ ≤ _ := g_lower ha hA
      _ ≤ a*b/(a+b)^2 * ((p+q)^2 / detC a b u v p q) := by
        have hj : 0 < J a a a := by unfold J; have := sub_nonneg.mpr hA; positivity
        exact mul_le_mul hs hr (by positivity) (by positivity)
      _ = a*b/detC a b u v p q * ((p+q)/(a+b))^2 := by rw [div_pow (p+q)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀ hc 2) (by positivity)
  have hpos : 0 ≤ √(a*b) / √(detC a b u v p q) * cof a b u v p q := by positivity
  nlinarith only [hg,hpos]

theorem mixed_opposite {a b y u v p : ℝ} (ha : 28/45 ≤ a) (hb : a ≤ b) (hy : a ≤ y)
    (hu : a ≤ u) (hv : a ≤ v) (hp : a ≤ p) (hB : b ≤ 1) (hY : y ≤ 1) (hU : u ≤ 1) :
    -(44/125) ≤ -(√(a*b) / √(detC a y u v p b)) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ := ha₀.trans_le hb
  have hA := hb.trans hB
  have hd := detC_floor ha le_rfl hy hu hv hp hb hA hY hU
  have hd₀ := hd.1.trans_le hd.2
  have hd₁ := detC_lower ⟨ha₀.le,hA⟩ ⟨hb₀.le,hB⟩ hy hu hv hp hY hU
  have hm : 0 ≤ 4*a^2-(1-a)*(1+b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  have he : 8*a*(1+a)*(a*b) ≤ detC a y u v p b := by
    apply le_trans _ hd₁
    linarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1+a) (sub_nonneg.mpr hB)) hm]
  have hf : (√(a*b) / √(detC a y u v p b))^2 ≤ (44/125)^2 := by
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ a*b), Real.sq_sqrt hd₀.le]
    calc
      _ ≤ 1/(8*a*(1+a)) := by
        rw [div_le_div_iff₀ hd₀ (by positivity)]
        linarith only [he]
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  nlinarith only [hf]

end CFMPA.Volume
