import Lean_Code.Interfaces.DiskStep

/-! R2 Lemma displace, including terminal edges incident on either pole. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open scoped Classical
variable {W : Type} {n : W → V4} {a b i j : W} (p : Poles n a b)
  {C : ℝ} (hn : WallNormals n) (hc : 1 ≤ C)

def coeff (C : ℝ) := (9 + 2*exp p.H + p.H)*C
include hc

theorem coeff_ge : 9*C ≤ p.coeff C := by
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  linarith [p.height.1,exp_pos p.H]

theorem coeff_pos : 0 ≤ p.coeff C := by linarith [p.coeff_ge hc]

include hn

theorem radial_a (hj : Off a b j) (h : -lorentz (n a) (n j) ≤ C) :
    p.radial a j ≤ p.h j + p.coeff C * p.radius j := by
  have he := p.separation hn j a
  rw [p.z_a,sub_zero,p.signed_a,p.signed_eq hj,Ball.lorentz_comm (n j)] at he
  have hr := p.radius_pos hn j
  have hh := mul_le_mul_of_nonneg_left h hr.le
  have hb := p.time_band hn hj
  have ht : 0 ≤ p.timeAt j := by linarith [hb.1.1,p.h_nonneg hn j]
  have ha : ¬ Off a b a := fun e => e.1 rfl
  have ha0 : p.timeAt a = 0 := by simp [timeAt,ha]
  rw [radial,if_neg (fun e => ha e.1),ha0,zero_sub,abs_neg,abs_of_nonneg ht]
  have hl := log_le_sub_one_of_pos
    (show 0 < ‖p.z j‖-p.radius j by linarith [(p.band hn hj).1])
  have hg : ‖p.z j‖ ≤ 1 + C*p.radius j := by
    have hc' : 0 < C := by linarith
    apply le_of_sq_le_sq _ (by positivity)
    have h2 := pow_le_pow_left₀ hr.le (le_mul_of_one_le_left hr.le hc) 2
    nlinarith only [hh,h2,he]
  linarith only [hl,hg,hb.2.1,hr,mul_le_mul_of_nonneg_right
    (show C ≤ p.coeff C by linarith [p.coeff_ge hc]) hr.le]

theorem radial_b (ne : a ≠ b) (hj : Off a b j) (h : -lorentz (n b) (n j) ≤ C) :
    p.radial b j ≤ p.h j + p.coeff C * p.radius j := by
  have he := p.separation hn j b
  rw [p.z_b,sub_zero,p.signed_b,p.signed_eq hj,Ball.lorentz_comm (n j)] at he
  have hr := p.radius_pos hn j
  have hb := p.time_band hn hj
  have ht : p.timeAt j ≤ p.H := by linarith [hb.1.2,p.h_nonneg hn j]
  have ha : ¬ Off a b b := fun e => e.2 rfl
  have ha0 : p.timeAt b = p.H := by simp [timeAt,ha,ne.symm]
  rw [radial,if_neg (fun e => ha e.1),ha0,abs_of_nonneg (sub_nonneg.mpr ht)]
  have he' : 1 ≤ exp p.H := one_le_exp p.height.1.le
  obtain ⟨hl,hu⟩ := p.band hn hj
  have hk : 0 ≤ exp p.H - p.radius j - ‖p.z j‖ := by linarith
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ p.radius j * exp p.H by positivity)
  have hg : exp p.H - (‖p.z j‖ + p.radius j) ≤ 2*exp p.H*C*p.radius j := by
    nlinarith only [he,hh,mul_pos hr (exp_pos p.H),
      mul_le_mul_of_nonneg_left (show 1 ≤ exp p.H - p.radius j + ‖p.z j‖ by linarith) hk]
  have hcp : 0 < C := by linarith
  have hd := log_lip he' (by linarith : 1 ≤ ‖p.z j‖+p.radius j)
    (show 0 ≤ 2*exp p.H*C*p.radius j by positivity) hg
  rw [log_exp] at hd
  have hC : 2*exp p.H*C ≤ p.coeff C :=
    mul_le_mul_of_nonneg_right (by linarith [p.height.1]) (by linarith)
  linarith only [hd,hb.2.2,mul_le_mul_of_nonneg_right hC hr.le]

theorem both_right (ne : a ≠ b) (h : -lorentz (n i) (n j) ≤ C) :
    p.turn i j ≤ p.ψ i + p.ψ j + p.coeff C*p.ρ j ∧
    p.radial i j ≤ p.h i + p.h j + p.coeff C*p.ρ j := by
  have h1 := p.coeff_pos hc
  by_cases hj : Off a b j
  · rw [ρ,if_pos hj]
    by_cases hi : Off a b i
    · have h2 := mul_le_mul_of_nonneg_right (p.coeff_ge hc) (p.radius_pos hn j).le
      exact ⟨(p.turn_step hn hi hj hc h).trans (add_le_add le_rfl h2),
        (p.radial_step hn hi hj hc h).trans (add_le_add le_rfl h2)⟩
    constructor
    · rw [turn,p.z_zero hi,div_zero,Complex.arg_zero,abs_zero]
      exact add_nonneg (add_nonneg (p.psi_nonneg hn _) (p.psi_nonneg hn _))
        (mul_nonneg h1 (p.radius_pos hn _).le)
    rw [Poles.h,if_neg hi,zero_add]
    by_cases e : i = a
    · subst i; exact p.radial_a hn hc hj h
    have eq : i = b := by by_contra hb; exact hi ⟨e,hb⟩
    subst i
    exact p.radial_b hn hc ne hj h
  rw [ρ,if_neg hj]
  constructor
  · rw [turn,p.z_zero hj,zero_div,Complex.arg_zero,abs_zero]
    exact add_nonneg (add_nonneg (p.psi_nonneg hn _) (p.psi_nonneg hn _))
      (mul_nonneg h1 (exp_pos p.H).le)
  have bounds (k : W) : 0 ≤ p.timeAt k ∧ p.timeAt k ≤ p.H := by
    by_cases hk : Off a b k
    · have H := (p.time_band hn hk).1
      constructor <;> linarith [p.h_nonneg hn k]
    rw [timeAt,if_neg hk]
    split <;> constructor <;> linarith [p.height.1]
  have hH : p.H ≤ p.coeff C := by
    have e := exp_pos p.H
    have := p.height.1
    unfold coeff
    nlinarith
  have hH' := hH.trans (le_mul_of_one_le_right h1 (one_le_exp p.height.1.le))
  rw [radial,if_neg (fun e => hj e.2),abs_le]
  constructor <;> linarith [bounds i,bounds j,p.h_nonneg hn i,p.h_nonneg hn j]

theorem both (ne : a ≠ b) (h : -lorentz (n i) (n j) ≤ C) :
    p.turn i j ≤ p.ψ i + p.ψ j + p.coeff C*min (p.ρ i) (p.ρ j) ∧
    p.radial i j ≤ p.h i + p.h j + p.coeff C*min (p.ρ i) (p.ρ j) := by
  rcases min_choice (p.ρ i) (p.ρ j) with he|he
  · rw [he,p.turn_symm,p.radial_symm hn,add_comm (p.ψ i),add_comm (p.h i)]
    exact p.both_right hn hc ne (by rw [Ball.lorentz_comm]; exact h)
  rw [he]
  exact p.both_right hn hc ne h
end CFMPA.Quant.Axis.Poles
