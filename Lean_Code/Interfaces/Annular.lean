import Lean_Code.Proofs.Quant.ProjectedTurn
import Lean_Code.Proofs.Quant.Limit

/-! R2 §6. Signed circle formulas directly in the actual lifted
wall development, following the finite-ball formulas of AxisDisks. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open scoped Classical
variable {W : Type} {n : W → V4} {a b i j : W} (p : Poles n a b)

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

def H := 2*log p.scale

def signed (i : W) := p.scale/(p.vec i 0+p.vec i 3)

theorem axes : p.vec b 0 = p.vec a 0 ∧ p.vec b 3 = -p.vec a 3 ∧
    p.vec a 3 ^ 2 - p.vec a 0 ^ 2 = 1 := by
  obtain ⟨hx,hy,⟨a1,a2,b1,b2⟩,⟨h0,h1⟩,he⟩ := p.aligned
  simp [lorentz,a1,a2,b1,b2,← he] at hx hy
  exact ⟨he.symm,by unfold vec; nlinarith only [hx,hy,h0,h1],
    by unfold vec; nlinarith only [hx]⟩

theorem height : 0 < p.H ∧ exp p.H = p.scale^2 ∧ cosh p.H = -lorentz (n a) (n b) := by
  have ha := p.aligned
  have h := chart_height p.time ha.4.1 p.axes.2.2
  rw [add_comm (p.M.mulVec (n a) 3)] at h
  refine ⟨mul_pos (by norm_num) (log_pos h.1),h.2.1,h.2.2.trans ?_⟩
  rw [← p.iso]
  change p.vec a 0 * p.vec a 0 + p.vec a 3 * p.vec a 3 = -lorentz (p.vec a) (p.vec b)
  rw [lorentz,p.axes.1,p.axes.2.1,show p.vec a 1 = 0 from ha.3.1,
    show p.vec a 2 = 0 from ha.3.2.1]
  ring

theorem signed_a : p.signed a = 1 := div_self p.scale_pos.ne'
theorem signed_b : p.signed b = -exp p.H := by
  unfold signed
  rw [p.height.2.1,p.axes.1,p.axes.2.1]
  have h := p.axes.2.2
  apply (div_eq_iff (by intro he; rw [show p.vec a 0 = p.vec a 3 by linarith] at h; linarith)).mpr
  unfold scale
  linear_combination -(p.vec a 0 + p.vec a 3)*h

theorem signed_eq (hi : Off a b i) : p.signed i = p.radius i := by
  rw [radius,if_pos hi]; rfl

theorem separation (hn : WallNormals n) (i j : W) :
    ‖p.z i - p.z j‖^2 - (p.signed i + p.signed j)^2 =
      2*p.signed i*p.signed j*(-lorentz (n i) (n j)-1) := by
  have den (k : W) : p.signed k * (p.vec k 0 + p.vec k 3) = p.scale := by
    apply div_mul_cancel₀
    by_cases h : k = a
    · subst k; exact p.scale_pos.ne'
    by_cases e : k = b
    · subst k
      rw [p.axes.1,p.axes.2.1]
      intro he
      have h := p.axes.2.2
      rw [show p.vec a 0 = p.vec a 3 by linarith] at h
      linarith
    exact (p.off_sep hn ⟨h,e⟩).1.ne'
  have centerEq (k : W) : p.z k = (p.signed k : ℂ)*rayOf (p.vec k) := by
    have h := p.aligned.3
    by_cases e : k = a
    · subst k
      simp only [z,center,ray,show rayOf (p.vec a) = 0 from Complex.ext h.1 h.2.1,mul_zero]
    by_cases e' : k = b
    · subst k
      simp only [z,center,ray,show rayOf (p.vec b) = 0 from Complex.ext h.2.2.1 h.2.2.2,mul_zero]
    rw [p.signed_eq ⟨e,e'⟩]
    rfl
  rw [centerEq,centerEq,← p.iso]
  exact signed_identity _ _ _ _ _ ((p.iso _ _).trans (hn.1 i)) ((p.iso _ _).trans (hn.1 j))
    (den i) (den j)

theorem z_a : p.z a = 0 := by
  rw [z,center,ray,show rayOf (p.vec a) = 0 from Complex.ext p.aligned.3.1 p.aligned.3.2.1,mul_zero]
theorem z_b : p.z b = 0 := by
  rw [z,center,ray,show rayOf (p.vec b) = 0 from Complex.ext p.aligned.3.2.2.1 p.aligned.3.2.2.2,mul_zero]

theorem r_lt (hn : WallNormals n) (hi : Off a b i) : p.radius i < exp p.H := by
  have H := (hn.2 _ _ hi.1.symm).1
  have G := (hn.2 _ _ hi.2.symm).1
  rw [← p.iso] at H G
  change lorentz (p.vec a) (p.vec i) ≤ -1 at H
  change lorentz (p.vec b) (p.vec i) ≤ -1 at G
  have h := p.aligned.3
  rw [lorentz,show p.vec a 1 = 0 from h.1,show p.vec a 2 = 0 from h.2.1] at H
  rw [lorentz,show p.vec b 1 = 0 from h.2.2.1,show p.vec b 2 = 0 from h.2.2.2,
    p.axes.1,p.axes.2.1] at G
  rw [p.height.2.1,← p.signed_eq hi,signed,scale,add_comm (p.vec a 0)]
  exact (radius_range (u := p.vec i 0) (z := p.vec i 3) (s := p.vec a 0)
    (t := p.vec a 3) p.time p.aligned.4.1 p.axes.2.2 (by linarith) (by linarith)).2.2

theorem band (hn : WallNormals n) (hi : Off a b i) :
    1 ≤ ‖p.z i‖ - p.radius i ∧ ‖p.z i‖ + p.radius i ≤ exp p.H := by
  have h₀ := p.separation hn i a
  have h₁ := p.separation hn i b
  rw [p.z_a, sub_zero, p.signed_a,p.signed_eq hi] at h₀
  rw [p.z_b, sub_zero, p.signed_b,p.signed_eq hi] at h₁
  have hpos : 0 < 2 * p.radius i := by linarith [p.radius_pos hn i]
  have hl := mul_nonneg hpos.le (show 0 ≤ -lorentz (n i) (n a) - 1 by linarith [(hn.2 _ _ hi.1).1])
  have hu := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hpos.le (neg_nonpos.mpr (exp_pos p.H).le))
    (show 0 ≤ -lorentz (n i) (n b) - 1 by linarith [(hn.2 _ _ hi.2).1])
  constructor
  · nlinarith only [hl,h₀,p.radius_pos hn i,norm_nonneg (p.z i)]
  · nlinarith only [hu,h₁,p.r_lt hn hi,norm_nonneg (p.z i)]

theorem apart_disks (hn : WallNormals n) (hi : Off a b i) (hj : Off a b j) (ne : i ≠ j) :
    Disjoint (Metric.ball (p.z i) (p.radius i)) (Metric.ball (p.z j) (p.radius j)) := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (p.radius_pos hn i).le) (p.radius_pos hn j).le)
    (show 0 ≤ -lorentz (n i) (n j) - 1 by linarith [(hn.2 _ _ ne).1])
  have he := p.separation hn i j
  rw [p.signed_eq hi,p.signed_eq hj] at he
  have hh : p.radius i + p.radius j ≤ ‖p.z i - p.z j‖ := by
    nlinarith only [h,he,norm_nonneg (p.z i - p.z j)]
  rw [Set.disjoint_left]
  intro z hz hw
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hz
  rw [Metric.mem_ball,dist_eq_norm] at hw
  exact hh.not_gt ((norm_sub_le_norm_sub_add_norm_sub _ z _).trans_lt (add_lt_add hz hw))
end CFMPA.Quant.Axis.Poles
