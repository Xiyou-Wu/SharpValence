import Lean_Code.Interfaces.NineMono
import Lean_Code.Proofs.Sharp.NineTrig
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! R2 lines 2760–2781. Two uniform lower bounds at a spoke.
Cosine secants and elementary bounds on the square roots replace the
three successive derivative estimates. Every constant is rational. -/
namespace CFMPA.Review.Nine
open CFMP7.Gram Real Set
variable {a b c d e f : ℝ}

private theorem secant {x l r u v : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlt : l < r)
    (hx : x ∈ Icc l r) (h1 : u + v*(r-l) ≤ cos l)
    (h2 : u ≤ cos r) : u + v*(r-x) ≤ cos x := by
  let s := (r-x)/(r-l)
  let t := (x-l)/(r-l)
  have st : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hlt.le)
  have tt : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hlt.le)
  have hsum : s+t=1 := by
    unfold s t
    rw [← add_div,show r-x+(x-l) = r-l by ring,div_self (sub_ne_zero.mpr hlt.ne')]
  have hlin : s*l+t*r=x := by
    unfold s t
    field_simp [sub_ne_zero.mpr hlt.ne']
    ring
  have H := strictConcaveOn_cos_Icc.concaveOn.2
    (show l ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_gt_three])
    (show r ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_gt_three])
    st tt hsum
  simp only [smul_eq_mul,hlin] at H
  apply le_trans _ H
  have E : s*(u+v*(r-l))+t*u = u+v*(r-x) := by
    linear_combination (u+v*r)*hsum - v*hlin
  rw [← E]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 st) (mul_le_mul_of_nonneg_left h2 tt)

private theorem lower_F (ha : a ∈ Icc (188/100) 2) :
    6796/10000 - 34/100*(2-a) ≤ angle a 2 2 2 2 1 := by
  let x := 6796/10000 - 34/100*(2-a)
  have hx : x ∈ Icc (6388/10000) (6796/10000) := by
    unfold x
    constructor <;> linarith [ha.1,ha.2]
  have hc := secant (u := 7/9) (v := 59/100) (by norm_num) (by norm_num)
    (by norm_num) hx
    (le_trans (by norm_num) (Sharp.cos_lo (6388/10000) (by norm_num))) Sharp.cos_6796.le
  have hq : face a 2 2 = (a+1)*(a+7) := by unfold face; ring
  have hq' : num a 2 2 2 2 1 = (a+1)*(9-a) := by unfold num; ring
  have hp : 0 < a+1 := by linarith [ha.1]
  have ht : 0 < a+7 := by linarith [ha.1]
  change x ≤ _
  rw [← Real.arccos_cos (show 0 ≤ x by linarith [hx.1]) (by linarith [hx.2,Real.pi_gt_three])]
  apply Real.arccos_le_arccos
  rw [hq,hq', ← pow_two,Real.sqrt_sq (mul_pos hp ht).le, mul_div_mul_left _ _ hp.ne']
  apply le_trans _ hc
  rw [div_le_iff₀ ht]
  unfold x
  linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1),ha.2]

private theorem den (ha : a ∈ Icc (188/100) 2) (he : e ∈ Icc 1 2) :
    20784/1000 - 10*(2-a) + 5*(e-1) ≤ √(face a 2 2 * face a 2 e) := by
  have hr : 5196/1000 - 12/10*(2-a) ≤ √(face a 2 2) := by
    apply Real.le_sqrt_of_sq_le
    unfold face
    linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1),ha.2]
  have hs : a+2+(e-1) ≤ √(face a 2 e) := by
    apply Real.le_sqrt_of_sq_le
    unfold face
    linarith only [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr he.1),he.1]
  rw [Real.sqrt_mul (face_pos (by linarith [ha.1]) (by norm_num) (by norm_num)).le]
  refine le_trans ?_ (mul_le_mul hr hs (by linarith [ha.1,he.1]) (sqrt_nonneg _))
  linarith only [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr he.1),
    sq_nonneg (2-a),ha.2,he.1]

private theorem beta_cos (ha : a ∈ Icc (188/100) 2) (he : e ∈ Icc 1 2)
    (hf : f ∈ Icc 1 2) :
    num a 2 2 2 e f / √(face a 2 2 * face a 2 e) ≤
      5774/10000 + 42/100*(2-a) + 21/100*((2-f)+(e-1)) := by
  have hd := den ha he
  have hd' : 195/10 ≤ √(face a 2 2 * face a 2 e) := by linarith only [hd,ha.1,he.1]
  have hn : num a 2 2 2 e f ≤ 12+2*(2-a)+6*(e-1)+3*(2-f) := by
    unfold num
    linarith only [sq_nonneg (2-a),mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr he.1),
      mul_nonneg (sub_nonneg.mpr hf.2) (by nlinarith [ha.1,ha.2] : 0 ≤ 4-a^2)]
  rw [div_le_iff₀ (by linarith only [hd'])]
  have H := mul_le_mul_of_nonneg_left hd'
    (show 0 ≤ 42/100*(2-a) + 21/100*((2-f)+(e-1)) by linarith [ha.2,he.1,hf.2])
  linarith only [hd,H,hn,ha.2,he.1,hf.2]

private theorem lower_beta (ha : a ∈ Icc (188/100) 2)
    (he : e ∈ Icc 1 2) (hf : f ∈ Icc 1 2) :
    955/1000 - 6/10*(2-a) - 3/10*((2-f)+(e-1)) ≤ angle a 2 2 2 e f := by
  let x := 955/1000 - 6/10*(2-a) - 3/10*((2-f)+(e-1))
  change x ≤ _
  by_cases low : x ≤ 6388/10000
  · have H : a ∈ Icc 1 2 := ⟨by linarith [ha.1], ha.2⟩
    have ht : (2:ℝ) ∈ Icc 1 2 := ⟨by norm_num,le_rfl⟩
    exact le_trans (by linarith [ha.1]) ((lower_F ha).trans (raise_to_F H ht ht ht he hf))
  have hx : x ∈ Icc (6388/10000) (955/1000) :=
    ⟨(not_le.mp low).le, by unfold x; linarith [ha.2,he.1,hf.2]⟩
  have hc := secant (u := 5774/10000) (v := 7/10) (by norm_num) (by norm_num)
    (by norm_num) hx
    (le_trans (by norm_num) (Sharp.cos_lo (6388/10000) (by norm_num)))
    (le_trans (by norm_num) (Sharp.cos_lo (955/1000) (by norm_num)))
  rw [← Real.arccos_cos (show 0 ≤ x by linarith [hx.1]) (by linarith [hx.2,Real.pi_gt_three])]
  apply Real.arccos_le_arccos
  unfold x at hc ⊢
  linarith only [hc,beta_cos ha he hf]

theorem spoke (a b c d e f : ℝ) (ha : a ∈ Icc (188/100) 2)
    (hb : b ∈ Icc 1 2) (hc : c ∈ Icc 1 2) (hd : d ∈ Icc 1 2)
    (he : e ∈ Icc 1 2) (hf : f ∈ Icc 1 2) :
    6796/10000 - 34/100*(2-a) ≤ angle a b c d e f ∧
    (b=2 → 955/1000 - 6/10*(2-a) - 3/10*((2-f)+(e-1)) ≤ angle a b c d e f) := by
  have H : a ∈ Icc 1 2 := ⟨by linarith [ha.1],ha.2⟩
  refine ⟨(lower_F ha).trans (raise_to_F H hb hc hd he hf), ?_⟩
  rintro rfl
  exact (lower_beta ha he hf).trans (raise_to_beta H hc hd he hf)

end CFMPA.Review.Nine
#print axioms CFMPA.Review.Nine.spoke
