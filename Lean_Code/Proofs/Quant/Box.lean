import Lean_Code.Proofs.Quant.Uniform

/-! R2 §8, a direct comparison of one ordinary angle with its own length.
No lower bound on the ratio between different local lengths is used. -/
namespace CFMPA.Quant
open CFMP7 Real

private theorem cmp_roots {F G A H M : ℝ} (ha : 0 ≤ A) (hm : 0 < M) (ham : A ≤ M)
    (hf : M ≤ F) (hg : M ≤ G) (hf' : 4 ≤ F-A) (hg' : 4 ≤ G-A) (hh : 4 ≤ H)
    (hid : (F-A)*(G-A) ≤ H^2) (hid' : H^2 ≤ (F-A)*(G-A)+9*A) :
    A - 9*A/8 ≤ √(F*G)-H ∧ √(F*G)-H ≤ A/M * √(F*G) := by
  have hf0 : 0 < F := hm.trans_le hf
  have hg0 : 0 < G := hm.trans_le hg
  have hf1 : 0 < F-A := by linarith
  have hg1 : 0 < G-A := by linarith
  let S := √((F-A)*(G-A))
  have hs : S^2 = (F-A)*(G-A) := sq_sqrt (by positivity)
  have hs0 : 4 ≤ S := le_sqrt_of_sq_le (by nlinarith only [mul_le_mul hf' hg' (by norm_num) hf1.le])
  constructor
  · have hs1 : A+S ≤ √(F*G) := by
      have hsum : 2*S ≤ (F-A)+(G-A) := by
        apply le_of_sq_le_sq _ (by linarith)
        linarith only [hs,sq_nonneg ((F-A)-(G-A))]
      apply le_sqrt_of_sq_le
      linarith only [hs,mul_le_mul_of_nonneg_left hsum ha]
    have hs2 : H ≤ S+9*A/8 := by
      apply le_of_sq_le_sq _ (by linarith)
      linarith only [hs,hid',mul_le_mul_of_nonneg_left hs0 ha,sq_nonneg A]
    linarith
  · let t := 1-A/M
    have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_one hm).mpr ham)
    have aux (x : ℝ) (hx : M ≤ x) : t*x ≤ x-A := by
      unfold t
      rw [sub_mul,one_mul,div_mul_eq_mul_div,sub_le_sub_iff_left,le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hx ha
    have hb : t*√(F*G) ≤ H := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [mul_pow,sq_sqrt (by positivity),show t^2*(F*G)=t*F*(t*G) by ring]
      exact (mul_le_mul (aux F hf) (aux G hg) (by positivity) hf1.le).trans hid
    unfold t at hb
    linarith only [hb]

theorem cosine_defect {a b c d e f : ℝ}
    (ha : a ∈ Set.Icc (1:ℝ) 2) (hb : b ∈ Set.Icc (1:ℝ) 2)
    (hc : c ∈ Set.Icc (1:ℝ) 2) (hd : d ∈ Set.Icc (1:ℝ) 2)
    (he : e ∈ Set.Icc (1:ℝ) 2) (hf : f ∈ Set.Icc (1:ℝ) 2)
    (hΔ : 0 ≤ Gram.delta a b c d e f) :
    7*(a^2-1)/216 ≤ 1 - cos (Gram.angle a b c d e f) ∧
    1 - cos (Gram.angle a b c d e f) ≤ 3*(a^2-1)/(a+1)^2 := by
  let A := a^2-1
  let H := b*c + d*e + a*(b*e+c*d)
  let F := Gram.face a b d
  let G := Gram.face a c e
  let M := (a+1)^2
  have ha0 : 0 ≤ A := sub_nonneg.mpr (one_le_pow₀ ha.1)
  have hm : 0 < M := by unfold M; have := ha.1; positivity
  have ham : A ≤ M := by unfold A M; linarith only [ha.1]
  have hM : 4 ≤ M-A := by unfold A M; linarith only [ha.1]
  have hF : M ≤ F := Gram.face_lower ha.1 hb.1 hd.1
  have hG : M ≤ G := Gram.face_lower ha.1 hc.1 he.1
  have hf0 := hm.trans_le hF
  have hg0 := hm.trans_le hG
  have h1 := one_le_mul_of_one_le_of_one_le hb.1 he.1
  have h2 := one_le_mul_of_one_le_of_one_le hc.1 hd.1
  have hid : H^2 = (F-A)*(G-A)+A*(b*e-c*d)^2 := by
    unfold H F G A Gram.face
    ring
  have hh : 4 ≤ H := by
    unfold H
    linarith only [one_le_mul_of_one_le_of_one_le hb.1 hc.1,
      one_le_mul_of_one_le_of_one_le hd.1 he.1,
      mul_le_mul ha.1 (add_le_add h1 h2) (by norm_num) (zero_le_one.trans ha.1)]
  have hu : (b*e-c*d)^2 ≤ 9 := by
    have h3 := mul_le_mul hb.2 he.2 (zero_le_one.trans he.1) (by norm_num)
    have h4 := mul_le_mul hc.2 hd.2 (zero_le_one.trans hd.1) (by norm_num)
    nlinarith only [mul_nonneg (show 0 ≤ 3-(b*e-c*d) by linarith only [h3,h2])
      (show 0 ≤ 3+(b*e-c*d) by linarith only [h1,h4])]
  obtain ⟨hl,hr⟩ := cmp_roots ha0 hm ham hF hG (by linarith) (by linarith) hh
    (H := H) (by rw [hid]; exact le_add_of_nonneg_right (by positivity))
    (by rw [hid]; linarith only [mul_le_mul_of_nonneg_left hu ha0])
  have hs : M ≤ √(F*G) := Gram.root_lower ha.1 hb.1 hc.1 hd.1 he.1
  have hpos := hm.trans_le hs
  have hs' : √(F*G) ≤ 27 := by
    have hF' : F ≤ 27 := (face_ceiling ha hb hd).trans (by norm_num [Gram.face])
    have hG' : G ≤ 27 := (face_ceiling ha hc he).trans (by norm_num [Gram.face])
    exact sqrt_le_iff.mpr ⟨by norm_num,by rw [sq]; exact mul_le_mul hF' hG' hg0.le (by norm_num)⟩
  rw [Gram.cos_angle ha.1 hb.1 hc.1 hd.1 he.1 hΔ]
  change 7*A/216 ≤ 1-(H-A*f)/√(F*G) ∧ 1-(H-A*f)/√(F*G) ≤ 3*A/M
  rw [show 1-(H-A*f)/√(F*G) = (√(F*G)-(H-A*f))/√(F*G) by rw [sub_div (√(F*G)),div_self hpos.ne']]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith only [hl,mul_le_mul_of_nonneg_left hf.1 ha0,mul_le_mul_of_nonneg_left hs' ha0]
  · rw [div_le_iff₀ hpos]
    have hh2 : A ≤ A/M * √(F*G) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hs ha0
    rw [mul_div_assoc]
    linarith only [hr,hh2,mul_le_mul_of_nonneg_left hf.2 ha0]

theorem hyp_ratio {x : ℝ} (hx : 0 ≤ x) :
    (cosh x ^ 2 - 1) / (cosh x + 1)^2 ≤ x^2/4 := by
  let t := x/2
  have ht : 0 ≤ t := div_nonneg hx (by norm_num)
  have he := CFMP7.Annulus.increase ht (f := fun z => z*cosh z-sinh z) (by
    intro z hz
    refine ⟨_, ((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z), ?_⟩
    linarith only [mul_nonneg hz.1 (sinh_nonneg_iff.mpr hz.1)])
  simp only [zero_mul,sinh_zero,sub_zero,sub_nonneg] at he
  have hsq := pow_le_pow_left₀ (sinh_nonneg_iff.mpr ht) he 2
  rw [mul_pow] at hsq
  have heq : cosh x = cosh t^2 + sinh t^2 := by rw [← cosh_two_mul]; unfold t; ring_nf
  have hp := cosh_pos x
  have h1 : cosh x - 1 ≤ x^2/4*(cosh x + 1) := by
    have hc := cosh_sq_sub_sinh_sq t
    have h2 : cosh x + 1 = 2*cosh t^2 := by linarith only [heq,hc]
    rw [h2]
    have ht2 : x = 2*t := by unfold t; ring
    linarith only [heq,hc,hsq,show x^2*cosh t^2 = 4*(t^2*cosh t^2) by rw [ht2]; ring]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ cosh x + 1)]

theorem angle_ratio {x b c d e f : ℝ} (hx : 0 ≤ x)
    (hu : cosh x ≤ 2) (hb : b ∈ Set.Icc (1:ℝ) 2)
    (hc : c ∈ Set.Icc (1:ℝ) 2) (hd : d ∈ Set.Icc (1:ℝ) 2)
    (he : e ∈ Set.Icc (1:ℝ) 2) (hf : f ∈ Set.Icc (1:ℝ) 2)
    (hΔ : 0 ≤ Gram.delta (cosh x) b c d e f) :
    Gram.angle (cosh x) b c d e f ∈ Set.Icc (x/4) (2*x) := by
  let α := Gram.angle (cosh x) b c d e f
  have ha : 0 ≤ α := Gram.angle_nonneg _ _ _ _ _ _
  have hp : α ≤ π := arccos_le_pi _
  obtain ⟨hl,hr⟩ := cosine_defect ⟨Gram.cosh_ge_one x,hu⟩ hb hc hd he hf hΔ
  change 7*(cosh x^2-1)/216 ≤ 1 - cos α at hl
  change 1 - cos α ≤ 3*(cosh x^2-1)/(cosh x+1)^2 at hr
  constructor
  · have hs := pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) 2
    rw [sinh_sq] at hs
    apply le_of_sq_le_sq _ ha
    linarith only [hs,hl,one_sub_sq_div_two_le_cos (x := α),sq_nonneg x]
  · have hh := Real.mul_le_sin (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2)) (by linarith only [hp])
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hh
    have hsq := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow (sin _) π, sin_sq_eq_half_sub,show 2*(α/2) = α by ring] at hsq
    have hπ : π^2 ≤ 10 := (pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2).trans (by norm_num)
    have hnon : 0 ≤ 1/2 - cos α/2 := by linarith only [cos_le_one α]
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2*x)
    rw [mul_div_assoc] at hr
    linarith only [hr,hsq,mul_le_mul_of_nonneg_left hπ hnon,hyp_ratio hx,sq_nonneg x]

end CFMPA.Quant
