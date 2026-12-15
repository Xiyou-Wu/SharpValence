import Lean_Code.Foundations.Geometry.Gram

/-! R2 §10, polynomial bounds for the cosine Gram determinant and its cofactors.
The angle ordering is 01, 02, 03, 12, 13, 23. -/
noncomputable section
namespace CFMPA.Volume
open CFMP7.Gram

def detC (x y u v p q : ℝ) := delta q p v u y x

def cof (x y u v p q : ℝ) :=
  ((y+x*u)*q+(x+y*u)*p+(1-u^2)*v) / face x y u

def In01 (a : ℝ) := a ∈ Set.Icc (0:ℝ) 1

private theorem delta_first {a A b c d e f : ℝ} (ha : 0 ≤ a) (h : a ≤ A)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : In01 f) :
    delta a b c d e f ≤ delta A b c d e f := by
  have hf₀ := hf.1
  have hf₁ : 0 ≤ 1 - f^2 := by nlinarith [hf.2]
  have hA := ha.trans h
  have h₀ := sub_nonneg.mpr h
  have hk : 0 ≤ (A-a)*((A+a)*(1-f^2)+2*(b*d+c*e+c*d*f+b*e*f)) := by positivity
  unfold delta
  linarith only [hk]

set_option maxHeartbeats 800000 in
theorem detC_mono {x y u v p q X Y U V P Q : ℝ} (hx : In01 x) (hy : In01 y)
    (hu : In01 u) (hv : In01 v) (hp : In01 p) (hq : In01 q)
    (hx' : x ≤ X) (hy' : y ≤ Y) (hu' : u ≤ U) (hv' : v ≤ V) (hp' : p ≤ P) (hq' : q ≤ Q)
    (hX : X ≤ 1) (hY : Y ≤ 1) (hU : U ≤ 1) :
    detC x y u v p q ≤ detC X Y U V P Q := by
  have h₁ := delta_first hx.1 hx' hy.1 hv.1 hu.1 hp.1 hq
  have h₂ := delta_first hy.1 hy' (hx.1.trans hx') hv.1 hu.1 hq.1 hp
  have h₃ := delta_first hu.1 hu' (hx.1.trans hx') hp.1 (hy.1.trans hy') hq.1 hv
  have h₄ := delta_first hv.1 hv' (hx.1.trans hx') (hy.1.trans hy') hp.1 hq.1
    (show In01 U from ⟨hu.1.trans hu',hU⟩)
  have h₅ := delta_first hp.1 hp' (hx.1.trans hx') (hu.1.trans hu') (hv.1.trans hv') hq.1
    (show In01 Y from ⟨hy.1.trans hy',hY⟩)
  have h₆ := delta_first hq.1 hq' (hy.1.trans hy') (hu.1.trans hu') (hv.1.trans hv')
    (hp.1.trans hp') (show In01 X from ⟨hx.1.trans hx',hX⟩)
  unfold detC
  unfold delta at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem detC_floor {a x y u v p q : ℝ} (ha : 28/45 ≤ a)
    (hx : a ≤ x) (hy : a ≤ y) (hu : a ≤ u) (hv : a ≤ v) (hp : a ≤ p) (hq : a ≤ q)
    (hX : x ≤ 1) (hY : y ≤ 1) (hU : u ≤ 1) :
    0 < (1+a)^3*(3*a-1) ∧ (1+a)^3*(3*a-1) ≤ detC x y u v p q := by
  have h₀ : 0 < a := by linarith
  have hi : In01 a := ⟨h₀.le,hx.trans hX⟩
  have h₁ : 0 < 3*a-1 := by linarith
  refine ⟨by positivity, ?_⟩
  convert detC_mono hi hi hi hi hi hi hx hy hu hv hp hq hX hY hU using 1
  unfold detC delta
  ring

theorem detC_upper {a b u v p q : ℝ} (ha : In01 a) (hb : In01 b)
    (hu : In01 u) (hv : In01 v) (hp : In01 p) (hq : In01 q) :
    detC a b u v p q ≤ (1+a)*(1+q)*(1+a+2*p+(1-a)*q) := by
  convert detC_mono ha hb hu hv hp hq le_rfl hb.2 hu.2 hv.2 le_rfl le_rfl ha.2 le_rfl le_rfl using 1
  unfold detC delta
  ring

theorem detC_lower {a b y u v p : ℝ} (ha : In01 a) (hb : In01 b)
    (hy : a ≤ y) (hu : a ≤ u) (hv : a ≤ v) (hp : a ≤ p) (hY : y ≤ 1) (hU : u ≤ 1) :
    (1+a)*(1+b)*(4*a^2-(1-a)*(1-b)) ≤ detC a y u v p b := by
  convert detC_mono ha ha ha ha ha hb le_rfl hy hu hv hp le_rfl ha.2 hY hU using 1
  unfold detC delta
  ring

theorem face_cos_pos {x y u : ℝ} (hx : 28/45 ≤ x) (hy : 28/45 ≤ y) (hu : 28/45 ≤ u) :
    0 < face x y u := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have up : 0 < u := by linarith
  unfold face
  nlinarith only [hx,hy,hu,xp,yp,up,show 0 < 2*x*y*u by positivity]

theorem cof_lower {x y u v p q : ℝ} (hx : 28/45 ≤ x) (hy : 28/45 ≤ y) (hu : 28/45 ≤ u)
    (hX : x ≤ 1) (hY : y ≤ 1) (hU : u ≤ 1) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q)/(x+y) ≤ cof x y u v p q := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have up : 0 < u := by linarith
  have h₀ := sub_nonneg.mpr hU
  have h₁ : 0 ≤ 1+u-y^2+x*y := by nlinarith
  have h₂ : 0 ≤ 1+u-x^2+x*y := by nlinarith
  have h₃ : 0 ≤ 1-u^2 := by nlinarith
  unfold cof
  rw [div_le_div_iff₀ (by positivity) (face_cos_pos hx hy hu)]
  unfold face
  linarith only [mul_nonneg (mul_nonneg h₀ h₁) hp,
    mul_nonneg (mul_nonneg h₀ h₂) hq, mul_nonneg (mul_nonneg h₃ hv) (add_nonneg xp.le yp.le)]

end CFMPA.Volume
