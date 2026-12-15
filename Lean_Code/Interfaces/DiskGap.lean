import Lean_Code.Interfaces.Annular
import Lean_Code.Proofs.Local.LogDisk

/-! R2 Lemma displace. In the actual development, the distance
between two disjoint Euclidean circles is at most a fixed multiple
of the radius of either circle. This directly controls the error of
every last-generation edge, without comparing visual spheres. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Annulus Metric
open scoped Classical

theorem log_lip {x y d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hd : 0 ≤ d) (h : x-y ≤ d) :
    log x - log y ≤ d := by
  have hp : 0 < y := by linarith
  rw [← log_div (by linarith) hp.ne']
  apply (log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hp)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith only [h,mul_le_mul_of_nonneg_left hy hd]

theorem angle_lip {x y : ℂ} (hy : 1 ≤ ‖y‖) : |(x/y).arg| ≤ 8*‖x-y‖ := by
  let d := ‖x-y‖
  have hd : 0 ≤ d := norm_nonneg _
  by_cases h : d < 1/2
  · have hh : d < ‖y‖ := by linarith
    have hu : x ∈ closedBall y d := mem_closedBall.mpr (dist_eq_norm x y).le
    apply (offset hd hh hu).trans
    have hα := alpha_le_half (width_nonneg hd hh)
    have hlog := log_le_sub_one_of_pos
      (div_pos (by linarith : 0 < ‖y‖ + d) (sub_pos.mpr hh))
    have he : (‖y‖ + d)/(‖y‖ - d) ≤ 1 + 4*d := by
      rw [div_le_iff₀ (sub_pos.mpr hh)]
      nlinarith only [mul_le_mul_of_nonneg_right (by linarith : 1/2 ≤ ‖y‖-d) hd]
    unfold width at hα ⊢
    change _ ≤ 8*d
    linarith
  exact (Complex.abs_arg_le_pi _).trans (by change π ≤ 8*d; linarith [Real.pi_lt_four])

theorem near_disk {x y : ℂ} {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : ‖x-y‖ ≤ r+b) :
    ∃ z ∈ closedBall x r, ‖z-y‖ ≤ b := by
  by_cases he : x = y
  · subst y
    exact ⟨x,mem_closedBall_self hr,by simpa⟩
  let d := ‖x-y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  by_cases hi : d ≤ r
  · exact ⟨y,mem_closedBall.mpr (by rw [dist_comm,dist_eq_norm]; exact hi),by simpa⟩
  let z := x + ((r/d : ℝ) : ℂ)*(y-x)
  refine ⟨z,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    unfold z
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr hd.le),norm_sub_rev]
    exact (div_mul_cancel₀ _ hd.ne').le
  have hz : z-y = ((1-r/d : ℝ) : ℂ)*(x-y) := by
    unfold z
    push_cast
    ring
  rw [hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr (le_of_not_ge hi)))]
  change (1-r/d)*d ≤ b
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hd.ne']
  exact sub_le_iff_le_add'.mpr h

namespace Poles
variable {W : Type} {n : W → V4} {a b i j : W} (p : Poles n a b)

theorem znorm (hn : WallNormals n) (hi : Off a b i) :
    1 ≤ ‖p.z i‖ ∧ p.radius i < ‖p.z i‖ ∧ p.z i ≠ 0 := by
  have hr := p.radius_pos hn i
  have hs := (p.band hn hi).1
  exact ⟨by linarith,by linarith,norm_pos_iff.mp (by linarith)⟩

theorem gap (hn : WallNormals n) (hi : Off a b i) (hj : Off a b j)
    {C : ℝ} (hc : 1 ≤ C) (h : -lorentz (n i) (n j) ≤ C) :
    ∃ z ∈ closedBall (p.z i) (p.radius i), 1 ≤ ‖z‖ ∧ ‖z-p.z j‖ ≤ C*p.radius j := by
  have hs := p.separation hn i j
  rw [p.signed_eq hi,p.signed_eq hj] at hs
  have hr := p.radius_pos hn i
  have hu := p.radius_pos hn j
  have hc' : 0 < C := by linarith
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*p.radius i*p.radius j by positivity)
  have he : ‖p.z i-p.z j‖ ≤ p.radius i+C*p.radius j := by
    apply le_of_sq_le_sq _ (by positivity)
    have h2 := pow_le_pow_left₀ hu.le (le_mul_of_one_le_left hu.le hc) 2
    nlinarith only [h1,h2,hs]
  obtain ⟨z,hz,hz'⟩ := near_disk hr.le (by positivity : 0 ≤ C*p.radius j) he
  refine ⟨z,hz,?_,hz'⟩
  have hv := mem_closedBall.mp hz
  rw [dist_eq_norm] at hv
  linarith [(abs_le.mp ((abs_norm_sub_norm_le z (p.z i)).trans hv)).1,(p.band hn hi).1]
end Poles
end CFMPA.Quant.Axis
