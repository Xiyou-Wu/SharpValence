import Lean_Code.Proofs.Sharp.NineTrig

/-! R2 L2711–2749. The original minorant suffices on the full box after
retaining the two subtracted products in the numerator when D ≥ 3. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7.Gram Real Set

private theorem estimates {h : ℝ} (hh : h^2 = 27) (hp : 0 ≤ h) :
    5 < h ∧ h < 6 ∧ h*(h-4) ≤ 6216/1000 ∧ 143/100 ≤ (h-4)^2 ∧ (h-4)^2 ≤ 2 := by
  have h1 : 5196/1000 < h := by nlinarith
  have h2 : h < 51962/10000 := by nlinarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · nlinarith
  constructor <;> nlinarith

private theorem minorant {x y h : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hh : h^2 = 27) (hp : 0 ≤ h) :
    h-(h-4)*(x+y) ≤ √(face 2 (2-x) (2-y)) := by
  obtain ⟨hl,hu,_,hk,hk'⟩ := estimates hh hp
  have h1 : 0 ≤ ((h-4)^2 - 1) * (x*(1-x) + y*(1-y)) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
      (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)))
  have h2 := mul_nonneg (sub_nonneg.mpr hk') (mul_nonneg hx.1 hy.1)
  apply Real.le_sqrt_of_sq_le
  unfold face
  linear_combination h1 + 2*h2 + (1-x-y)*hh

private theorem product_bound {x y z w : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hz : z ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
    27 - 6216/1000*(x+y+(z+w)) + 143/100*(x+y)*(z+w) ≤
      √(face 2 (2-x) (2-y) * face 2 (2-z) (2-w)) := by
  let h := √27
  have hh : h^2 = 27 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ h := Real.sqrt_nonneg _
  obtain ⟨hl,hu,ha,hb,_⟩ := estimates hh hp
  have hr := face_pos (by norm_num : (1:ℝ) ≤ 2)
    (by linarith [hx.2] : 1 ≤ 2-x) (by linarith [hy.2] : 1 ≤ 2-y)
  rw [Real.sqrt_mul hr.le]
  have h0 : 0 ≤ h - (h-4)*(z+w) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ h-4)
      (by linarith [hz.2,hw.2] : 0 ≤ 2-(z+w))]
  refine le_trans ?_ (mul_le_mul (minorant hx hy hh hp) (minorant hz hw hh hp)
    h0 (Real.sqrt_nonneg _))
  have a := mul_le_mul_of_nonneg_right ha (add_nonneg (add_nonneg hx.1 hy.1) (add_nonneg hz.1 hw.1))
  have b := mul_le_mul_of_nonneg_right hb (mul_nonneg (add_nonneg hx.1 hy.1) (add_nonneg hz.1 hw.1))
  linear_combination a + b - hh

private theorem cubic {D L : ℝ} (hd : D ∈ Icc 0 4) (hl : 0 ≤ L) (hl' : D-2 ≤ L) :
    21-6*D+2*(D^2/4)-L ≤ (7/9-D/24)*(27-6216/1000*D+143/100*(D^2/4)) := by
  have fact : (7/9-D/24)*(27-6216/1000*D+143/100*(D^2/4)) -
      (21-6*D+2*(D^2/4)-L) = L + D * (121/3000 + (667/18000)*D - (143/9600)*D^2) := by ring
  apply sub_nonneg.mp
  rw [fact]
  rcases le_total D 3 with h|h
  · apply add_nonneg hl
    apply mul_nonneg hd.1
    nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr h)]
  · have hh : -1/4 ≤ 121/3000 + (667/18000)*D - (143/9600)*D^2 := by
      nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr hd.2), hd.2]
    nlinarith [mul_le_mul_of_nonneg_left hh hd.1, hd.2]

private theorem ratio_bound {x y z w : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hz : z ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
    num 2 (2-x) (2-z) (2-y) (2-w) 1 ≤
    (7/9-(x+y+(z+w))/24)*√(face 2 (2-x) (2-y) * face 2 (2-z) (2-w)) := by
  let D := x+y+(z+w)
  let L := x*z+y*w
  let M := (x+y)*(z+w)
  have hd : D ∈ Icc 0 4 := ⟨add_nonneg (add_nonneg hx.1 hy.1) (add_nonneg hz.1 hw.1),
    by unfold D; linarith [hx.2,hy.2,hz.2,hw.2]⟩
  have hl : 0 ≤ L := add_nonneg (mul_nonneg hx.1 hz.1) (mul_nonneg hy.1 hw.1)
  have hl' : D - 2 ≤ L := by
    unfold D L
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hz.2),
      mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hw.2)]
  have hm : M ≤ D^2/4 := by unfold D M; nlinarith [sq_nonneg ((x+y)-(z+w))]
  have hn : num 2 (2-x) (2-z) (2-y) (2-w) 1 = 21-6*D+2*M-L := by
    unfold D M L num
    ring
  rw [hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_bound hx hy hz hw)
    (by linarith [hd.2] : 0 ≤ 7/9-D/24))
  rw [mul_assoc (143/100:ℝ) (x+y)]
  change 21-6*D+2*M-L ≤ (7/9-D/24)*(27-6216/1000*D+143/100*M)
  have hc : 0 ≤ 2 - (7/9-D/24)*(143/100) := by linarith [hd.1]
  linarith only [cubic hd hl hl', mul_le_mul_of_nonneg_left hm hc]

private theorem upper_face {b d : ℝ} (hb : b ∈ Icc 1 2) (hd : d ∈ Icc 1 2) :
    face 2 b d ≤ 27 := by
  unfold face
  nlinarith [hb.1,hd.1,hb.2,hd.2,mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hd.2),
    mul_le_mul hb.2 hd.2 (by linarith [hd.1]) (by norm_num : (0:ℝ) ≤ 2)]

private theorem ratio_cost (b c d e f : ℝ)
    (hb : b ∈ Icc 1 2) (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) :
    num 2 b c d e f / √(face 2 b d * face 2 c e) ≤
      7/9 - ((2-b)+(2-c)+(2-d)+(2-e))/24 - (f-1)/9 := by
  have H (t : ℝ) (ht : t ∈ Icc 1 2) : 2-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have h := ratio_bound (H _ hb) (H _ hd) (H _ hc) (H _ he)
  simp only [sub_sub_cancel] at h
  have hr := face_pos (by norm_num : (1:ℝ) ≤ 2) hb.1 hd.1
  have hs := face_pos (by norm_num : (1:ℝ) ≤ 2) hc.1 he.1
  have hz : √(face 2 b d * face 2 c e) ≤ 27 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, (mul_le_mul (upper_face hb hd) (upper_face hc he)
      hs.le (by norm_num)).trans (by norm_num)⟩
  have hnum : num 2 b c d e f = num 2 b c d e 1 - 3*(f-1) := by unfold num; ring
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hr hs)), hnum]
  linarith only [h, mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hf.1)]

theorem nine_floor (b c d e f : ℝ)
    (hb : b ∈ Icc 1 2) (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) : 6796/10000 ≤ angle 2 b c d e f := by
  have hh : num 2 b c d e f / √(face 2 b d * face 2 c e) ≤ cos (6796/10000) := by
    linarith only [ratio_cost b c d e f hb hc hd he hf, cos_6796,hb.2,hc.2,hd.2,he.2,hf.1]
  have h := Real.arccos_le_arccos hh
  rwa [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h

theorem nine_cost (b c d e f : ℝ)
    (hb : b ∈ Icc 1 2) (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) (hsmall : angle 2 b c d e f ≤ 85/100) :
    (2-b)+(2-c)+(2-d)+(2-e)+(f-1) ≤ 19*(angle 2 b c d e f - 6796/10000) := by
  have hl := nine_floor b c d e f hb hc hd he hf
  have hs := small_slope hl hsmall
  have hr := ratio_cost b c d e f hb hc hd he hf
  have hp : -1 < num 2 b c d e f / √(face 2 b d * face 2 c e) := by
    apply Real.arccos_lt_pi.mp
    exact lt_of_le_of_lt hsmall (by linarith [Real.pi_gt_three])
  have hu : num 2 b c d e f / √(face 2 b d * face 2 c e) ≤ 1 := by
    linarith only [hr,hb.2,hc.2,hd.2,he.2,hf.1]
  have heq : cos (angle 2 b c d e f) = num 2 b c d e f / √(face 2 b d * face 2 c e) :=
    Real.cos_arccos hp.le hu
  linarith only [hl,hs,hr,heq,hf.1]

end CFMPA.Sharp
