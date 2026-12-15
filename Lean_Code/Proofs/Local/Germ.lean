import Lean_Code.Proofs.Volume.Expansion
import Lean_Code.Proofs.Volume.Legendre

/-! R2 §9. Compute the derivative of the angular inverse weight, and
control its Taylor remainder between any two points in the small cube. -/
noncomputable section
namespace CFMPA.Variance
open CFMPA.Hessian CFMP7 CFMP7.Cell Set Real Filter Topology Metric

theorem g_deriv (v : Six) (i : Fin 6) :
    fderiv ℝ g 0 v i = -linear (reorder i v) := by
  let L : ℝ → Six := fun t => t • v
  have hd : HasDerivAt L v 0 := by simpa [L] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hg := g_analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (show 0 = L 0 by simp [L])
  let y := fun t (j : Fin 6) => L t j * (g (L t) j)^2
  have hy : HasDerivAt y v 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa [Function.comp_def,L] using (hasDerivAt_pi.mp hd j).mul ((hasDerivAt_pi.mp hg j).pow 2)
  have hy' : HasDerivAt (fun t => reorder i (y t)) (reorder i v) 0 :=
    hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mp hy _
  have hR := ratio_analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hy' (by ext; simp [reorder, y, L])
  rw [ratio_fderiv] at hR
  have h1 := (hasDerivAt_pi.mp hg i).mul hR
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa [L] using hd.continuousAt.tendsto
  have hh : (fun t => g (L t) i * ratio (reorder i (y t))) =ᶠ[𝓝 0] fun _ => (1:ℝ) :=
    (ht.eventually g_eq).mono (fun t h => h i)
  have he := h1.unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq hh)
  have hy0 : y 0 = 0 := by ext; simp [y,L]
  simp only [Function.comp_apply,hy0,reorder_zero,ratio_zero,mul_one,
    show L 0 = 0 by simp [L],g_zero,Pi.one_apply,one_mul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem uniform_g :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
    ∀ (r : ℝ), 0 ≤ r → r ≤ ρ → ∀ x y : Six, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖g x - g y‖ ≤ C * ‖x-y‖ ∧
      ‖g x - g y - fderiv ℝ g 0 (x-y)‖ ≤ C * r * ‖x-y‖ := by
  have hs : ContDiffAt ℝ 2 g 0 := g_analytic.contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨B,hB,h⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ρ,hρ,hq⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.bound.and (hs.eventually (by norm_num)))
  let C := B + ‖fderiv ℝ g 0‖
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,min ρ 1,hC,by positivity,?_⟩
  intro r hr hr' x y hx hy
  let S := closedBall (0 : Six) r
  have he (z : Six) (hz : z ∈ S) : DifferentiableAt ℝ g z ∧
      ‖fderiv ℝ g z - fderiv ℝ g 0‖ ≤ B*r := by
    obtain ⟨hu,hd'⟩ := hq (closedBall_subset_closedBall (le_min_iff.mp hr').1 hz)
    refine ⟨hd'.differentiableAt (by norm_num),hu.trans ?_⟩
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (by simpa [S] using hz) hB.le
  have hx' : x ∈ S := by simpa [S] using hx
  have hy' : y ∈ S := by simpa [S] using hy
  constructor
  · apply (convex_closedBall (0 : Six) r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z hz => (he z hz).1) _ hy' hx'
    intro z hz
    unfold C
    linarith only [(he z hz).2, norm_sub_norm_le (fderiv ℝ g z) (fderiv ℝ g 0),
      mul_le_of_le_one_right hB.le (le_min_iff.mp hr').2]
  · let f := fun z => g z - fderiv ℝ g 0 z
    have hh (z) (hz : z ∈ S) : HasFDerivAt f (fderiv ℝ g z - fderiv ℝ g 0) z :=
      (he z hz).1.hasFDerivAt.sub (fderiv ℝ g 0).hasFDerivAt
    have hb (z) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ C*r := by
      rw [(hh z hz).fderiv]
      exact (he z hz).2.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (norm_nonneg _)) hr)
    have hc := (convex_closedBall (0 : Six) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hh z hz).differentiableAt) hb hy' hx'
    rw [map_sub,sub_sub_sub_comm]
    exact hc

theorem diag_dist (y : Six) (i : Fin 6) : ‖y - diag (y i)‖ ≤ 2 * √(Volume.D y) := by
  let μ := (∑ j, y j)/6
  have h (j : Fin 6) : |y j - μ| ≤ √(Volume.D y) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    apply (Finset.single_le_sum (s := Finset.univ) (f := fun k => (y k - μ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
    unfold μ
    rw [Volume.variance,Volume.D]
    linarith only [Volume.Uo_nonneg y,Volume.spread_nonneg y]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, diag]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (h i),abs_le.mp (h j)]

set_option maxHeartbeats 1500000 in
theorem d_identity (y : Six) (a t : ℝ) :
    let v := y - diag a
    let w := diag a + t • v
    (∑ i, v i * linear (reorder i (w - diag (w i)))) = t * Volume.D y / 8 := by
  simp only [Fin.sum_univ_succ,linear,reorder,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,diag,Volume.D,Volume.spread,Volume.Uo,Volume.opp]
  ring!

end CFMPA.Variance
