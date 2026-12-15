import Lean_Code.Foundations.Geometry.Concentric
import Lean_Code.Foundations.Annulus.Chart

/-! Signed radii in a prescribed Lorentz frame. The two walls are circles
of radii 1 and -exp H. The same separation identity applies to all pairs. -/
noncomputable section
namespace CFMP7.Annulus
open Ball Spec Real Winding

private theorem signed_identity (u v : V4) (a b k : ℝ)
    (hu : lorentz u u = 1) (hv : lorentz v v = 1)
    (ha : a * (u 0 + u 3) = k) (hb : b * (v 0 + v 3) = k) :
    ‖(a : ℂ) * rayOf u - (b : ℂ) * rayOf v‖ ^ 2 - (a+b)^2 =
      2*a*b*(-lorentz u v - 1) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [rayOf, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  unfold lorentz at *
  linear_combination a^2 * hu + b^2 * hv +
    (a * (u 0 - u 3) - b * (v 0 - v 3)) * (ha - hb)

private theorem time_positive (M : Mat4) (u w : V4) (hf : 0 < M 0 0)
    (hi : ∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y)
    (h : 0 < u 0 + w 0) (a : M.mulVec u 1 = 0) (b : M.mulVec u 2 = 0)
    (c : M.mulVec w 1 = 0) (d : M.mulVec w 2 = 0)
    (e : M.mulVec u 3 = -M.mulVec w 3) (f : M.mulVec u 0 = M.mulVec w 0) :
    0 < M.mulVec u 0 := by
  have H := hi (u+w) (Pi.single 0 1)
  rw [Matrix.mulVec_add,Matrix.mulVec_single_one] at H
  simp [lorentz,Matrix.col,a,b,c,d,e,← f] at H
  by_contra! hn
  nlinarith only [H,h,mul_nonpos_of_nonpos_of_nonneg hn hf.le]

private theorem chart_height {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hu : t^2 - s^2 = 1) :
    1 < t+s ∧ exp (2*log (t+s)) = (t+s)^2 ∧
    cosh (2*log (t+s)) = s*s + t*t := by
  have hk : 1 < t+s := by nlinarith [sq_nonneg s]
  have h : exp (2*log (t+s)) = (t+s)^2 := by
    rw [two_mul,exp_add,exp_log (by linarith : 0 < t+s),sq]
  have hinv : (t+s)⁻¹ = t-s := inv_eq_of_mul_eq_one_right (by nlinarith)
  refine ⟨hk,h,?_⟩
  rw [cosh_eq,h,exp_neg,h,← inv_pow,hinv]
  ring

private theorem radius_range {s t u z : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hu : t^2 - s^2 = 1) (a : 1 ≤ s*u - t*z) (b : 1 ≤ s*u + t*z) :
    0 < u+z ∧ 0 < (t+s)/(u+z) ∧ (t+s)/(u+z) < (t+s)^2 := by
  have h : 0 < u := pos_of_mul_pos_right (by linarith : 0 < s*u) hs.le
  have H : s < t := by nlinarith
  have hh : 1 < t*(u+z) := by nlinarith only [b,mul_lt_mul_of_pos_right H h]
  have hp := pos_of_mul_pos_right (by linarith : 0 < t*(u+z)) ht.le
  have hk := add_pos ht hs
  refine ⟨hp,div_pos hk hp,(div_lt_iff₀ hp).mpr ?_⟩
  rw [sq,mul_assoc]
  exact lt_mul_of_one_lt_right hk (by nlinarith only [hh,mul_pos hs hp])

variable {V : Type} {D : Ball.Complex V} {v : Tet V} {p : V → V3} {n : V → V4}

structure Signed (v : Tet V) (p : V → V3) (n : V → V4) where
  H : ℝ
  pos : 0 < H
  height : cosh H = X p (v 0) (v 1)
  r : V → ℝ
  left : r (v 0) = 1
  right : r (v 1) = -exp H
  zeroL : rayOf (n (v 0)) = 0
  zeroR : rayOf (n (v 1)) = 0
  range : ∀ i, away v i → 0 < r i ∧ r i < exp H
  identity : ∀ i j, ‖(r i : ℂ) * rayOf (n i) - (r j : ℂ) * rayOf (n j)‖^2 -
    (r i + r j)^2 = 2*r i*r j*(X p i j - 1)


theorem signed_of_frame (hp : Representative D p) (v : Tet V) (M : Mat4)
    (hf : 0 < M 0 0)
    (hi : ∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y) :
    let N := fun i => M.mulVec (normal (p i))
    N (v 0) 1 = 0 → N (v 0) 2 = 0 → N (v 1) 1 = 0 → N (v 1) 2 = 0 →
    0 < N (v 0) 3 → N (v 1) 3 < 0 → N (v 0) 0 = N (v 1) 0 →
    Nonempty (Signed v p N) := by
  intro N a b c d ht hw f
  have unit (i) : lorentz (N i) (N i) = 1 := (hi _ _).trans (normal_unit (hp.1 _))
  have pair (i j) : X p i j = -lorentz (N i) (N j) := congrArg Neg.neg (hi _ _).symm
  have h₀ := unit (v 0)
  have h₁ := unit (v 1)
  simp only [lorentz,a,b,c,d,← f,zero_mul,add_zero] at h₀ h₁
  have e : N (v 0) 3 = -N (v 1) 3 := by
    nlinarith only [h₀,h₁,ht,hw]
  have pos (i) : 0 < normal (p i) 0 :=
    div_pos zero_lt_one (sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  let s := N (v 0) 0
  let t := N (v 0) 3
  have hs : 0 < s := time_positive M _ _ hf hi (add_pos (pos _) (pos _)) a b c d e f
  have hu : t^2 - s^2 = 1 := by unfold t s; nlinarith only [h₀]
  obtain ⟨hk,he,hcos⟩ := chart_height hs ht hu
  let r (i) := (t+s)/(N i 0 + N i 3)
  have hl : r (v 0) = 1 := by
    change (t+s)/(s+t) = 1
    rw [add_comm s,div_self (add_pos ht hs).ne']
  have ez : N (v 1) 3 = -t := by unfold t; linarith only [e]
  have hr : r (v 1) = -(t+s)^2 := by
    unfold r
    rw [← f,ez]
    change (t+s)/(s + -t) = _
    have hne : s + -t ≠ 0 := by intro hh; rw [show s = t by linarith only [hh]] at hu; linarith
    apply (div_eq_iff hne).mpr
    linear_combination -(t+s)*hu
  have range (i) (h : away v i) :
      0 < N i 0 + N i 3 ∧ 0 < r i ∧ r i < (t+s)^2 := by
    have H := X_ge hp h.1.symm
    have G := X_ge hp h.2.symm
    simp only [pair,lorentz,a,b,c,d,← f,ez,zero_mul,add_zero] at H G
    apply radius_range hs ht hu
    · unfold s; linarith only [H]
    · unfold s; linarith only [G]
  refine ⟨⟨2*log (t+s),mul_pos (by norm_num) (log_pos hk),?_,r,hl,?_,?_,?_,?_,?_⟩⟩
  · rw [hcos,pair,lorentz,a,b,c,d,← f,ez]
    unfold t s
    ring
  · rw [he]; exact hr
  · exact Complex.ext a b
  · exact Complex.ext c d
  · rw [he]; exact fun i h => (range i h).2
  · have den (i) : r i * (N i 0 + N i 3) = t+s := by
      by_cases h : i = v 0
      · rw [h,hl,one_mul]; exact add_comm s t
      by_cases g : i = v 1
      · rw [g,hr,← f,ez]
        change -(t+s)^2 * (s + -t) = _
        linear_combination (t+s)*hu
      exact div_mul_cancel₀ _ (range i ⟨h,g⟩).1.ne'
    intro i j
    rw [pair]
    exact signed_identity _ _ _ _ _ (unit i) (unit j) (den i) (den j)

end CFMP7.Annulus
