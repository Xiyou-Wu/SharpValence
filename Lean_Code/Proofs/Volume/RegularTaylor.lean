import Lean_Code.Proofs.Physical
import Lean_Code.Proofs.Family.Regular

/-! R2 2053–2067. Volume at the ideal endpoint is understood by
continuous extension. The derivative identities hold on (0,π/3). -/
noncomputable section
namespace CFMPA.Volume
open Real Set Filter Topology CFMP7 CFMP7.Realization CFMPA.Global CFMPA.Oct CFMPA.Density

theorem regular_derivatives {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (π/3)) :
    HasDerivAt CFMPA.R (-3 * rLen t) t ∧ 0 < deriv rLen t := by
  let L (s) := Hessian.invLength (diag s)
  have hc : diag t ∈ Hessian.cube := fun _ => ht
  have ha := Hessian.invLength_right hc
  have hd : L t ∈ Hessian.domain := by
    refine ⟨Hessian.invLength_pos hc,?_⟩
    unfold L
    rw [ha]
    exact fun _ => ⟨ht.1,ht.2.trans (by linarith [pi_pos])⟩
  have hg : HasDerivAt diag (diag 1) t := hasDerivAt_pi.mpr fun _ => hasDerivAt_id' t
  let v := fderiv ℝ Hessian.invLength (diag t) (diag 1)
  have hl : HasDerivAt L v t :=
    (Hessian.invLength_analytic hc).differentiableAt.hasFDerivAt.comp_hasDerivAt t hg
  have he : angle ∘ L =ᶠ[𝓝 t] diag := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact Hessian.invLength_right (show diag s ∈ Hessian.cube from fun _ => hs)
  have hv : fderiv ℝ angle (L t) v = diag 1 :=
    ((Hessian.block_diff _ hd.2).hasFDerivAt.comp_hasDerivAt t hl).unique
      (hg.congr_of_eventuallyEq he)
  constructor
  · have hb := (blockVolume_deriv _ hd).comp_hasDerivAt t hl
    have hu : ∀ i, L t i = rLen t := fun i => inv_diag t i 0
    rw [schlafli_apply,hv] at hb
    simp only [hu,diag,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] at hb
    convert hb using 1
    ring
  · have hn : v ≠ 0 := by
      intro h
      have hh := congrFun hv 0
      simp [h,diag] at hh
    have hj := Hessian.jacobian_positive_of_preconnected Local.ordinary_preconnected _ hd _ hn
    have hu (i : I) : v i = deriv rLen t := by
      have heq : (fun s => L s i) = rLen := funext fun s => inv_diag s i 0
      rw [← heq]
      exact (hasDerivAt_pi.mp hl i).deriv.symm
    rw [hv] at hj
    simpa [hu,diag] using hj

theorem regular_second {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (π/3)) :
    deriv (deriv CFMPA.R) t = -3 * deriv rLen t ∧ deriv (deriv CFMPA.R) t < 0 := by
  have he : deriv CFMPA.R =ᶠ[𝓝 t] (fun s => -3 * rLen s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (regular_derivatives hs).1.deriv
  rw [he.deriv_eq,deriv_const_mul_field]
  exact ⟨rfl,mul_neg_of_neg_of_pos (by norm_num) (regular_derivatives ht).2⟩

theorem regular_expansion : ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
    ∀ t ∈ Ioc (0:ℝ) ρ, |CFMPA.R t - (v8 - 3/2*t^2 - 5/16*t^4)| ≤ K*t^6 := by
  obtain ⟨r,K,hr,hK,h⟩ := trial_estimates
  refine ⟨min r (2*π/7),6*K,by positivity,by positivity,?_⟩
  intro t ht
  obtain ⟨hp,hu⟩ := ht
  obtain ⟨ht',ht7⟩ := le_min_iff.mp hu
  obtain ⟨hl,ha,ho⟩ := rLen_properties v8 t hp ht7
  have hnorm : ‖diag t‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => by
      change ‖t‖ ≤ r
      rwa [Real.norm_eq_abs,abs_of_pos hp]
  obtain ⟨hb,hc⟩ := h v8 (diag t) (fun _ => hp) hnorm
  have hlo := hc (diag (rLen t)) (fun _ => hl.le)
  have hhi := (obj_min (cov_convex _) (cov_deriv _) (fun _ => hl) (fun _ => hp.le) ha).trans hb
  have he : poly v8 (diag t) = v8 - 3/2*t^2 - 5/16*t^4 := by
    simp [poly,sq,Q,diag,adj,opp]
    ring
  have hs : sixth (diag t) = 6*t^6 := by simp [sixth,diag]
  rw [CFMPA.R,← regular_normalized v8 blockVolume blockVolume_deriv regular_limit hp ht7,← ho,abs_le]
  rw [he,hs] at hhi hlo
  constructor <;> linarith! only [hhi,hlo]

theorem regular_length_expansion : ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
    ∀ t ∈ Ioc (0:ℝ) ρ, |rLen t - (t + 5/12*t^3)| ≤ K*t^5 := by
  obtain ⟨ρ,B,hr,hB,h⟩ := taylor_exists
  refine ⟨min (π/5) (min (ρ/2) (1/2)),32*B + 56*(B+1),by positivity,by positivity,?_⟩
  intro t ht
  obtain ⟨hp,hu⟩ := ht
  obtain ⟨ht1,ht2⟩ := le_min_iff.mp hu
  obtain ⟨ht3,ht4⟩ := le_min_iff.mp ht2
  obtain ⟨hl,ha,_⟩ := rLen_properties 0 t hp (by linarith [pi_pos])
  have hs : rLen t ≤ 2*t := by linarith [Family.Reg.length_small hp ht1]
  have hs' : rLen t ≤ ρ := by linarith
  have hb := h (diag (rLen t)) (rLen t) hl hs' (fun _ => hl) (fun _ => le_rfl) 0
  have hc := angle_cubic h hB hl (by linarith) hs'
    (x:=diag (rLen t)) (fun _ => hl) (fun _ => le_rfl) 0
  rw [ha] at hc hb
  change |t-rLen t| ≤ (B+1)*(rLen t)^3 at hc
  rw [show lin (diag (rLen t)) 0 = -(5/12)*(rLen t)^2 by simp [lin,diag]; ring] at hb
  change |t / rLen t - (1 + -(5/12)*(rLen t)^2)| ≤ _ at hb
  have h1 : |t - (1 + -(5/12)*(rLen t)^2)*rLen t| ≤ 32*B*t^5 := by
    have hu := mul_le_mul_of_nonneg_right hb hl.le
    have hg : |t / rLen t - (1 + -(5/12)*(rLen t)^2)| * rLen t =
        |t - (1 + -(5/12)*(rLen t)^2)*rLen t| := by
      conv_lhs => rhs; rw [← abs_of_pos hl]
      rw [← abs_mul, sub_mul,div_mul_cancel₀ _ hl.ne']
    rw [hg] at hu
    exact hu.trans (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hs 5) hB.le])
  have h2 : |t^3-(rLen t)^3| ≤ 56*(B+1)*t^5 := by
    have hj : t^2+t*rLen t+(rLen t)^2 ≤ 7*t^2 := by
      nlinarith only [pow_le_pow_left₀ hl.le hs 2,mul_le_mul_of_nonneg_left hs hp.le]
    rw [show t^3-(rLen t)^3 = (t-rLen t)*(t^2+t*rLen t+(rLen t)^2) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ t^2+t*rLen t+(rLen t)^2)]
    have hk := hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hs 3) (by positivity))
    exact (mul_le_mul hk hj (by positivity) (by positivity)).trans_eq (by ring)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2]

end CFMPA.Volume
