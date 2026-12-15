import Lean_Code.Interfaces.DiskGap
import Lean_Code.Proofs.Descent.Cylinder

/-! R2 Lemma displace. Simultaneous one-step control in the logarithmic
cylinder and for the absolute shortest angular displacement. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Annulus CFMPA.Annulus Metric
open scoped Classical

theorem cylinder_lip {x y : ℂ} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    cylinder (log ‖x‖) x (log ‖y‖) y ≤ 9 * ‖x-y‖ := by
  obtain ⟨hl,hu⟩ := abs_le.mp (abs_norm_sub_norm_le x y)
  have he : |log ‖x‖ - log ‖y‖| ≤ ‖x-y‖ := by
    rw [abs_le]
    constructor
    · linarith only [log_lip hy hx (norm_nonneg (x-y)) (by linarith)]
    exact log_lip hx hy (norm_nonneg _) hu
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  have ha := pow_le_pow_left₀ (abs_nonneg _) (angle_lip (x := x) hy) 2
  rw [sq_abs] at hs ha
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hs,ha,sq_nonneg ‖x-y‖]⟩

namespace Poles
variable {W : Type} {n : W → V4} {a b i j k : W} (p : Poles n a b)

def h (i : W) := if Off a b i then halfWidth p.z p.radius i else 0
def ψ (i : W) := spread (p.h i)
def ρ (i : W) := if Off a b i then p.radius i else exp p.H
def timeAt (i : W) := if Off a b i then tau (p.z i) (p.radius i) else if i = a then 0 else p.H
def turn (i j : W) := |(p.z j / p.z i).arg|
def radial (i j : W) := if Off a b i ∧ Off a b j then
    cylinder (p.timeAt i) (p.z i) (p.timeAt j) (p.z j) else |p.timeAt i - p.timeAt j|

theorem h_nonneg (hn : WallNormals n) (i : W) : 0 ≤ p.h i := by
  unfold h
  split
  · exact div_nonneg (width_nonneg (p.radius_pos hn _).le (p.znorm hn ‹_›).2.1) (by norm_num)
  exact le_rfl

theorem psi_nonneg (hn : WallNormals n) (i : W) : 0 ≤ p.ψ i :=
  arctan_nonneg.mpr (sinh_nonneg_iff.mpr (p.h_nonneg hn _))

theorem rho_pos (hn : WallNormals n) (i : W) : 0 < p.ρ i := by
  unfold ρ
  split
  · exact p.radius_pos hn i
  exact exp_pos _

theorem time_band (hn : WallNormals n) (hi : Off a b i) :
    (0 ≤ p.timeAt i - p.h i ∧ p.timeAt i + p.h i ≤ p.H) ∧
    p.timeAt i - p.h i = log (‖p.z i‖ - p.radius i) ∧
    p.timeAt i + p.h i = log (‖p.z i‖ + p.radius i) := by
  have h := tau_interval (p.radius_pos hn i).le (p.znorm hn hi).2.1
  obtain ⟨hl,hu⟩ := p.band hn hi
  simp only [timeAt,if_pos hi,Poles.h,halfWidth]
  refine ⟨⟨?_,?_⟩,h.2,h.1⟩
  · rw [h.2]; exact log_nonneg hl
  rw [h.1]
  exact (log_le_log (by linarith [p.radius_pos hn i]) hu).trans_eq (log_exp _)

theorem z_zero (hi : ¬ Off a b i) : p.z i = 0 := by
  by_cases e : i = a
  · rw [e,p.z_a]
  have he : i = b := by by_contra hb; exact hi ⟨e,hb⟩
  rw [he,p.z_b]

theorem turn_symm (i j : W) : p.turn i j = p.turn j i := by
  rw [turn,turn,← inv_div,Complex.abs_arg_inv]

theorem turn_tri (hn : WallNormals n) (hk : Off a b k) (i j : W) :
    p.turn i j ≤ p.turn i k + p.turn k j := by
  by_cases hi : Off a b i
  · by_cases hj : Off a b j
    · rw [add_comm]
      exact arg_triangle (p.znorm hn hj).2.2 (p.znorm hn hi).2.2 (p.znorm hn hk).2.2
    simp [turn,p.z_zero hj]
  simp [turn,p.z_zero hi]

theorem radial_symm (hn : WallNormals n) (i j : W) : p.radial i j = p.radial j i := by
  by_cases ij : Off a b i ∧ Off a b j
  · rw [radial,if_pos ij,radial,if_pos ij.symm]
    exact cylinder_swap _ _ (p.znorm hn ij.1).2.2 (p.znorm hn ij.2).2.2
  rw [radial,if_neg ij,radial,if_neg (fun h => ij h.symm)]
  exact abs_sub_comm _ _

theorem radial_time (i j : W) : |p.timeAt i - p.timeAt j| ≤ p.radial i j := by
  rw [radial]
  split
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_rfl

theorem radial_tri (hn : WallNormals n) (hk : Off a b k) (i j : W) :
    p.radial i j ≤ p.radial i k + p.radial k j := by
  by_cases hij : Off a b i ∧ Off a b j
  · rw [radial,if_pos hij,radial,if_pos ⟨hij.1,hk⟩,radial,if_pos ⟨hk,hij.2⟩]
    exact cylinder_triangle _ _ _ (p.znorm hn hij.1).2.2 (p.znorm hn hij.2).2.2 (p.znorm hn hk).2.2
  rw [radial,if_neg hij]
  exact (abs_sub_le _ (p.timeAt k) _).trans (add_le_add (p.radial_time _ _) (p.radial_time _ _))

theorem radial_point (hn : WallNormals n) (hi : Off a b i) {z : ℂ}
    (hz : z ∈ closedBall (p.z i) (p.radius i)) :
    cylinder (log ‖z‖) z (p.timeAt i) (p.z i) ≤ p.h i := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨p.h_nonneg hn i,?_⟩
  rw [timeAt,if_pos hi,h,if_pos hi]
  exact disk_bound (p.radius_pos hn i) (p.znorm hn hi).2.1 hz

theorem turn_step (hn : WallNormals n) (hi : Off a b i) (hj : Off a b j)
    {C : ℝ} (hc : 1 ≤ C) (h : -lorentz (n i) (n j) ≤ C) :
    p.turn i j ≤ p.ψ i + p.ψ j + 9*C*p.radius j := by
  obtain ⟨z,hz,hz',hg⟩ := p.gap hn hi hj hc h
  have h0 := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
  have ha := arg_triangle (p.znorm hn hj).2.2 (p.znorm hn hi).2.2 h0
  rw [arg_swap (p.znorm hn hj).2.2 h0] at ha
  have hs : |(z/p.z i).arg| ≤ p.ψ i := by
    rw [ψ,Poles.h,if_pos hi]
    exact offset (p.radius_pos hn _).le (p.znorm hn hi).2.1 hz
  unfold turn
  linarith only [ha,hs,angle_lip (x := z) (p.znorm hn hj).1,hg,p.psi_nonneg hn j,norm_nonneg (z-p.z j)]

theorem radial_step (hn : WallNormals n) (hi : Off a b i) (hj : Off a b j)
    {C : ℝ} (hc : 1 ≤ C) (h : -lorentz (n i) (n j) ≤ C) :
    p.radial i j ≤ p.h i + p.h j + 9*C*p.radius j := by
  obtain ⟨z,hz,hz',hg⟩ := p.gap hn hi hj hc h
  have h0 := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
  have h1 := (p.znorm hn hi).2.2
  have h2 := (p.znorm hn hj).2.2
  have ha := cylinder_triangle (p.timeAt i) (p.timeAt j) (log ‖z‖) h1 h2 h0
  rw [cylinder_swap _ _ h1 h0] at ha
  rw [radial,if_pos ⟨hi,hj⟩]
  have hb := cylinder_triangle (log ‖z‖) (p.timeAt j) (log ‖p.z j‖) h0 h2 h2
  linarith only [ha,hb,cylinder_lip hz' (p.znorm hn hj).1,hg,p.radial_point hn hi hz,
    p.radial_point hn hj (mem_closedBall_self (p.radius_pos hn j).le)]
end Poles
end CFMPA.Quant.Axis
