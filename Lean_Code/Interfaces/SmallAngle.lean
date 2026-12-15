import Lean_Code.Proofs.Quant.Box

/-! R2 §8. An upper angle bound for small lengths with no upper bound on
the four adjacent cosh-variables. -/
namespace CFMPA.Review
open CFMP7 Real
set_option maxHeartbeats 1500000

private theorem broad_face {a b d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    (b+d)^2 + ((a+1)^2-4) ≤ Gram.face a b d := by
  unfold Gram.face
  linarith only [mul_nonneg (sub_nonneg.mpr ha)
    (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hb hd))]

private theorem broad_root {a b c d e : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    2*(b+c+d+e)-8+(a+1)^2 ≤ √(Gram.face a b d * Gram.face a c e) := by
  have hm : 0 ≤ (a+1)^2-4 := by nlinarith
  refine le_trans (b := (b+d)*(c+e)+((a+1)^2-4)) ?_ ?_
  · linarith only [mul_nonneg (by linarith : 0 ≤ b+d-2) (by linarith : 0 ≤ c+e-2)]
  apply le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul (broad_face ha hb hd) (broad_face ha hc he)
    (add_nonneg (sq_nonneg _) hm) (Gram.face_pos ha hb hd).le)
  linarith only [mul_nonneg hm (sq_nonneg (b+d-(c+e)))]

private theorem broad_ratio {S f M R : ℝ} (hs : 4 ≤ S) (hm : 0 < M) (hM : M ≤ 4.4)
    (hr : 2*S-8+M ≤ R) (hf' : f ≤ 18.3) (hu : f ≤ 1 + 4.9*(S/4)^2) :
    M*f ≤ 7.2*R := by
  by_contra! h
  have hfl : 7.2 < f := by
    by_contra! h'
    linarith only [mul_le_mul_of_nonneg_left h' hm.le,h,hs,hr]
  have sub : S ≤ 4+2.2*(5*f/36-1) := by
    linarith only [h,hr,mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hfl.le)]
  have H := pow_le_pow_left₀ (by linarith : 0 ≤ S) sub 2
  linarith only [H,hu,mul_nonneg (sub_nonneg.mpr hfl.le) (sub_nonneg.mpr hf'),hfl,hf']

private theorem broad_gap {F G A H M R : ℝ} (ha : 0 ≤ A) (hm : 0 < M) (ham : A ≤ M)
    (hf : M ≤ F) (hg : M ≤ G) (hh : 0 ≤ H) (hid : (F-A)*(G-A) ≤ H^2)
    (hR : R = √(F*G)) : R-H ≤ A/M * R := by
  let t := 1-A/M
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_one hm).mpr ham)
  have aux (x : ℝ) (hx : M ≤ x) : t*x ≤ x-A := by
    unfold t
    rw [sub_mul,one_mul,div_mul_eq_mul_div,sub_le_sub_iff_left,le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hx ha
  have h : t*R ≤ H := by
    have hf' := hm.trans_le hf
    have hg' := hm.trans_le hg
    apply le_of_sq_le_sq _ hh
    rw [hR,mul_pow,sq_sqrt (by positivity),show t^2*(F*G)=t*F*(t*G) by ring]
    exact (mul_le_mul (aux F hf) (aux G hg) (by positivity) (by linarith)).trans hid
  unfold t at h
  linarith only [h]

private theorem broad_cosh {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ 0.43) :
    (cosh x+1)^2 ≤ 4.4 := by
  have h := (Quant.hyp_ratio hx)
  have hc := cosh_pos x
  have hx2 := pow_le_pow_left₀ hx hxl 2
  rw [div_le_iff₀ (by positivity)] at h
  have hu : cosh x ≤ 1.097 := by
    by_contra! hg
    linarith only [h,mul_le_mul_of_nonneg_right hx2 (sq_nonneg (cosh x+1)),
      mul_nonneg (sub_nonneg.mpr hg.le) hc.le, hg]
  exact (pow_le_pow_left₀ (by positivity) (add_le_add_left hu 1) 2).trans (by norm_num)

private theorem broad_cos {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ 0.43) :
    2.05*x^2 ≤ 1-cos (2.10*x) := by
  let t := 2.10*x/2
  have ht : 0 ≤ t := by unfold t; positivity
  have h := CFMP7.Annulus.increase ht (f := fun z => sin z - (z-z^3/6)) (by
    intro z hz
    refine ⟨_,(hasDerivAt_sin z).sub ((hasDerivAt_id' z).sub
      (((hasDerivAt_id' z).pow 3).div_const 6)),?_⟩
    linarith only [one_sub_sq_div_two_le_cos (x := z)])
  norm_num at h
  have hn : 0 ≤ t-t^3/6 := by
    have hl : t ≤ 0.46 := by unfold t; linarith
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hl 2) ht,ht]
  have H := pow_le_pow_left₀ hn (by linarith only [h] : t-t^3/6 ≤ sin t) 2
  rw [sin_sq_eq_half_sub,show 2*t=2.10*x by unfold t; ring] at H
  have hsq := sq_nonneg (t^3)
  unfold t at H hsq
  linarith only [H,hsq,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxl 2) (sq_nonneg x),sq_nonneg x]

theorem angle_small {x b c d e f : ℝ} (hx : 0 ≤ x) (hxl : x ≤ 0.43)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hf' : f ≤ 18.3) (hu : f ≤ 1 + 4.9*((b+c+d+e)/4)^2)
    (hΔ : 0 ≤ Gram.delta (cosh x) b c d e f) :
    Gram.angle (cosh x) b c d e f ≤ 2.10*x := by
  let a := cosh x
  let A := a^2-1
  let M := (a+1)^2
  let H := b*c + d*e + a*(b*e+c*d)
  let F := Gram.face a b d
  let G := Gram.face a c e
  let R := √(F*G)
  have ha : 1 ≤ a := Gram.cosh_ge_one x
  have hA : 0 ≤ A := sub_nonneg.mpr (one_le_pow₀ ha)
  have hm : 0 < M := by unfold M; positivity
  have hf0 : M ≤ F := Gram.face_lower ha hb hd
  have hg0 : M ≤ G := Gram.face_lower ha hc he
  have hR : 0 < R := hm.trans_le (Gram.root_lower ha hb hc hd he)
  have hid : (F-A)*(G-A) ≤ H^2 := by
    have Eq : H^2 = (F-A)*(G-A)+A*(b*e-c*d)^2 := by unfold H F G A Gram.face; ring
    rw [Eq]; exact le_add_of_nonneg_right (by positivity)
  have gap := broad_gap hA hm (by unfold A M; linarith only [ha]) hf0 hg0
    (by unfold H; positivity) hid (show R = √(F*G) from rfl)
  have ratio := broad_ratio (by linarith : 4 ≤ b+c+d+e) hm (broad_cosh hx hxl)
    (broad_root ha hb hc hd he) hf' hu
  change M*f ≤ 7.2*R at ratio
  have Hf : A*f ≤ 7.2*(A/M)*R := by
    rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc,le_div_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left ratio hA]
  have hdcos : 1-cos (Gram.angle a b c d e f) ≤ 8.2*(A/M) := by
    rw [Gram.cos_angle ha hb hc hd he hΔ]
    change 1-(H-A*f)/R ≤ _
    rw [sub_le_comm, le_div_iff₀ hR]
    linarith only [gap,Hf]
  have ht : 2.10*x ≤ π := by linarith [Real.pi_gt_three]
  rw [← arccos_cos (show 0 ≤ 2.10*x by positivity) ht]
  apply Real.arccos_le_arccos
  rw [← Gram.cos_angle ha hb hc hd he hΔ]
  have hyp : A/M ≤ x^2/4 := Quant.hyp_ratio hx
  linarith only [hdcos,broad_cos hx hxl,hyp]

end CFMPA.Review
#print axioms CFMPA.Review.angle_small
