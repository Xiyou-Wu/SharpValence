import Lean_Code.Foundations.Geometry.Gram
/-! Unrestricted partial-derivative identities reused from phase8/dev/CFMP8/Gram.lean. -/
noncomputable section
namespace CFMP7.Gram
variable {a b c d e f : ℝ}
/-- Opposite cosh coordinate, on the full open ordinary domain. -/
theorem angle_opp (hs : 0 < a^2-1) (hq : 0 < face a b d * face a c e)
    (ht : 0 < delta a b c d e f) :
    HasDerivAt (fun x => angle a b c d e x)
      (Real.sqrt (a^2-1) / Real.sqrt (delta a b c d e f)) f := by
  let q := face a b d * face a c e
  let s := a^2-1
  let v (x : ℝ) := num a b c d e x / Real.sqrt q
  have hv : HasDerivAt v (-s / Real.sqrt q) f := by
    unfold v num
    simpa only [s, mul_one] using
      ((((hasDerivAt_id' f).const_mul (a^2-1)).const_sub
        (b*c+d*e+a*(b*e+c*d))).div_const (Real.sqrt q))
  have heq : 1 - v f ^ 2 = s * delta a b c d e f / q := by
    unfold v
    rw [div_pow, Real.sq_sqrt hq.le]
    unfold s q
    rw [← gram, sub_div, div_self hq.ne']
  have hpos : 0 < 1-v f ^ 2 := by rw [heq]; exact div_pos (mul_pos hs ht) hq
  have hinner := Real.hasDerivAt_arccos (x := v f)
    (by intro ht'; rw [ht'] at hpos; norm_num at hpos)
    (by intro ht'; rw [ht'] at hpos; norm_num at hpos)
  have heq' : -(1 / Real.sqrt (1-v f^2)) * (-s / Real.sqrt q) =
      Real.sqrt s / Real.sqrt (delta a b c d e f) := by
    rw [heq, Real.sqrt_div (mul_pos hs ht).le, Real.sqrt_mul hs.le]
    have hs' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hq' : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
    have ht' := Real.sqrt_pos.mpr ht
    field_simp
    nlinarith only [Real.sq_sqrt hs.le]
  rw [show Real.sqrt (a^2-1) / Real.sqrt (delta a b c d e f) = _ from heq'.symm]
  exact hinner.comp f hv

def adj (a b c d e f : ℝ) : ℝ :=
  (d^2-1)*c - (b*d+a)*e - (b+a*d)*f

private theorem simplify_adj {D E N s t n u L : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hs : 0 < s) (ht : 0 < t)
    (hg : D*E-N^2=s*t) (hL : N*u - n*D = s*L) :
    -(1 / Real.sqrt (1 - (N / Real.sqrt (D*E))^2)) *
      ((n * Real.sqrt (D*E) - N * (2*u*E / (2*Real.sqrt (D*E)))) /
      (Real.sqrt (D*E))^2) = Real.sqrt s / Real.sqrt t * L / D := by
  have hq := mul_pos hD hE
  have heq : 1 - (N / Real.sqrt (D*E))^2 = s*t / (D*E) := by
    rw [div_pow, Real.sq_sqrt hq.le, ← hg, sub_div, div_self hq.ne']
  rw [heq, Real.sqrt_div (mul_pos hs ht).le, Real.sqrt_mul hs.le]
  have hs' := Real.sqrt_pos.mpr hs
  have hq' := Real.sqrt_pos.mpr hq
  have ht' := Real.sqrt_pos.mpr ht
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hs.le, Real.sq_sqrt hq.le]
  grind

theorem angle_adj (hs : 0 < a^2-1) (hD : 0 < face a b d)
    (hE : 0 < face a c e) (ht : 0 < delta a b c d e f) :
    HasDerivAt (fun x => angle a x c d e f)
      (Real.sqrt (a^2-1) / Real.sqrt (delta a b c d e f) * adj a b c d e f /
        face a b d) b := by
  have hN : HasDerivAt (fun x => num a x c d e f) (c+a*e) b := by
    convert (((((hasDerivAt_id' b).mul_const c).add_const (d*e)).add
      ((((hasDerivAt_id' b).mul_const e).add_const (c*d)).const_mul a)).sub_const
        ((a^2-1)*f)) using 1
    ring
  have hF : HasDerivAt (fun x => face a x d) (2*(b+a*d)) b := by
    convert (((((hasDerivAt_id' b).pow 2).const_add (a^2-1)).add_const (d^2)).add
      (((hasDerivAt_id' b).const_mul (2*a)).mul_const d)) using 1
    ring
  have hq := mul_pos hD hE
  have hv := hN.div ((hF.mul_const (face a c e)).sqrt hq.ne')
    (Real.sqrt_pos.mpr hq).ne'
  let v := num a b c d e f / Real.sqrt (face a b d * face a c e)
  have heq : 1-v^2 = (a^2-1)*delta a b c d e f / (face a b d * face a c e) := by
    unfold v
    rw [div_pow, Real.sq_sqrt hq.le, ← gram, sub_div, div_self hq.ne']
  have hpos : 0 < 1-v^2 := by rw [heq]; exact div_pos (mul_pos hs ht) hq
  have hinner := Real.hasDerivAt_arccos (x := v)
    (by intro ht'; rw [ht'] at hpos; norm_num at hpos)
    (by intro ht'; rw [ht'] at hpos; norm_num at hpos)
  have hL : num a b c d e f * (b+a*d) - (c+a*e)*face a b d =
      (a^2-1)*adj a b c d e f := by unfold num face adj; ring
  rw [← simplify_adj hD hE hs ht (gram a b c d e f) hL]
  exact hinner.comp b hv

open Real in
theorem cosh_deriv (x : ℝ) : HasDerivAt cosh (sinh x) x := by
  have hn := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg
  rw [show cosh = (fun t : ℝ => (exp t + exp (-t)) / 2) from funext Real.cosh_eq,
    Real.sinh_eq]
  convert (((Real.hasDerivAt_exp x).add hn).div_const 2) using 1
  ring

open Real in
private theorem sinh_pos {x : ℝ} (hx : 0 < x) : 0 < sinh x := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

open Real in
private theorem le_cosh (x : ℝ) : 1 ≤ cosh x := by
  nlinarith only [Real.cosh_pos x, Real.sinh_sq x, sq_nonneg (sinh x)]

open Real in
theorem length_adj {A B : ℝ} (ha : 0 < A) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ht : 0 < delta (cosh A) (cosh B) c d e f) :
    HasDerivAt (fun x => angle (cosh A) (cosh x) c d e f)
      (sinh A * sinh B * adj (cosh A) (cosh B) c d e f /
        (face (cosh A) (cosh B) d * sqrt (delta (cosh A) (cosh B) c d e f))) B := by
  have hs : 0 < cosh A ^ 2 - 1 := by rw [← Real.sinh_sq]; exact pow_pos (sinh_pos ha) 2
  have h := (angle_adj hs (face_pos (le_cosh A) (le_cosh B) hd)
    (face_pos (le_cosh A) hc he) ht).comp B (cosh_deriv B)
  rw [← Real.sinh_sq, Real.sqrt_sq (sinh_pos ha).le] at h
  convert h using 1
  ring

open Real in
theorem length_opp {A F : ℝ} (ha : 0 < A) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (ht : 0 < delta (cosh A) b c d e (cosh F)) :
    HasDerivAt (fun x => angle (cosh A) b c d e (cosh x))
      (sinh A * sinh F / sqrt (delta (cosh A) b c d e (cosh F))) F := by
  have hs : 0 < cosh A ^ 2 - 1 := by rw [← Real.sinh_sq]; exact pow_pos (sinh_pos ha) 2
  have h := (angle_opp hs (mul_pos (face_pos (le_cosh A) hb hd)
    (face_pos (le_cosh A) hc he)) ht).comp F (cosh_deriv F)
  rw [← Real.sinh_sq, Real.sqrt_sq (sinh_pos ha).le] at h
  convert h using 1
  ring

open Real in
theorem jacobian_adj {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (ht : 0 < delta (cosh A) (cosh B) c d e f) :
    deriv (fun x => angle (cosh A) (cosh x) c d e f) B =
    deriv (fun x => angle (cosh B) (cosh x) c d f e) A := by
  have hp : delta (cosh B) (cosh A) c d f e = delta (cosh A) (cosh B) c d e f := by
    unfold delta; ring
  have ht' := ht
  rw [← hp] at ht'
  rw [(length_adj ha hc hd he ht).deriv, (length_adj hb hc hd hf ht').deriv,
    hp, show face (cosh B) (cosh A) d = face (cosh A) (cosh B) d by unfold face; ring]
  unfold adj
  ring

open Real in
theorem jacobian_opp {A F : ℝ} (ha : 0 < A) (hf : 0 < F) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ht : 0 < delta (cosh A) b c d e (cosh F)) :
    deriv (fun x => angle (cosh A) b c d e (cosh x)) F =
    deriv (fun x => angle (cosh F) b d c e (cosh x)) A := by
  have hp : delta (cosh F) b d c e (cosh A) = delta (cosh A) b c d e (cosh F) := by
    unfold delta; ring
  have ht' := ht
  rw [← hp] at ht'
  rw [(length_opp ha hb hc hd he ht).deriv, (length_opp hf hb hd hc he ht').deriv, hp,
    mul_comm (sinh A)]

end CFMP7.Gram
