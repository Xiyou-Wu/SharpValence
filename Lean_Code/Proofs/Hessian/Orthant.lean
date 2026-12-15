import Lean_Code.Proofs.SecondVariation

/-! R2, §2. Closed-orthant C¹ statements with the partial derivatives on every face. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Cell CFMP7.Spec CFMP7.Realization Set Filter Topology Real

private theorem orthant_unique (I : Type) [Fintype I] :
    UniqueDiffOn ℝ (Ici (0 : I → ℝ)) := by
  apply uniqueDiffOn_convex (convex_Ici _)
  have ho : IsOpen {z : I → ℝ | ∀ i, 0 < z i} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact ⟨fun _ => 1, mem_interior_iff_mem_nhds.mpr <|
    mem_of_superset (ho.mem_nhds (fun _ => zero_lt_one)) (fun _ hz i => (hz i).le)⟩

private theorem on_orthant {I : Type} [Fintype I] {f : (I → ℝ) → ℝ}
    {g : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, 0 ≤ x → HasFDerivWithinAt f (g x) (Ici 0) x) (hc : Continuous g) :
    ContDiffOn ℝ 1 f (Ici 0) := by
  apply (contDiffOn_succ_iff_fderivWithin (n := 0) (orthant_unique I)).mpr
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact hc.continuousOn.congr fun x hx => (hd x hx).fderivWithin (orthant_unique I x hx)

theorem cov_deriv_within (b : ℝ) (L : Six) (hL : L ∈ orthant) :
    HasFDerivWithinAt (cov b) (angleForm L) orthant L := by
  rw [HasFDerivWithinAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hh : Continuous (fun y => ‖angleForm y - angleForm L‖) :=
    (form_cont.sub continuous_const).norm
  have hb : ∀ᶠ y in 𝓝 L, ‖angleForm y - angleForm L‖ < c :=
    (hh.tendsto L).eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with K hK hnorm
  have h1 := cov_support b hL hK
  have h2 := cov_support b hK hL
  rw [← neg_sub K L,map_neg] at h2
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
  refine le_trans ?_ ((angleForm K - angleForm L).le_opNorm (K-L) |>.trans
    (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _)))
  refine le_trans ?_ (le_abs_self _)
  rw [ContinuousLinearMap.sub_apply]
  linarith

theorem cov_C1 (b : ℝ) : ContDiffOn ℝ 1 (cov b) orthant :=
  on_orthant (cov_deriv_within b) form_cont

theorem cov_partial (b : ℝ) (L : Six) (hL : L ∈ orthant) (i : Fin 6) :
    fderivWithin ℝ (cov b) orthant L (Pi.single i 1) = angle L i := by
  rw [(cov_deriv_within b L hL).fderivWithin (orthant_unique _ L hL),angleForm_apply]
  simp [Pi.single_apply]

variable {T : Type} (P : Pairing T) [Fintype T] [Fintype (Edge P)]

theorem energy_C1 (b : ℝ) : ContDiffOn ℝ 1 (energy P (cov b)) (Ici 0) :=
  on_orthant (energy_deriv_within P b) (force_cont P)

open scoped Classical in
theorem energy_partial (b : ℝ) (L : Edge P → ℝ) (hL : 0 ≤ L) (e : Edge P) :
    fderivWithin ℝ (energy P (cov b)) (Ici 0) L (Pi.single e 1) = theta P L e - 2*π := by
  rw [(energy_deriv_within P b L hL).fderivWithin (orthant_unique _ L hL),force_apply]
  simp [Pi.single_apply]

theorem energy_convex (b : ℝ) : ConvexOn ℝ (Ici 0) (energy P (cov b)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a d ha hd had
  let z := a • x + d • y
  have hz : z ∈ Ici (0 : Edge P → ℝ) := convex_Ici _ hx hy ha hd had
  have h := add_le_add (mul_le_mul_of_nonneg_left (energy_support P b hz hx) ha)
    (mul_le_mul_of_nonneg_left (energy_support P b hz hy) hd)
  have he : a • (x-z) + d • (y-z) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,had,one_smul,sub_self]
  have h0 := congrArg (force P z) he
  rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at h0
  change energy P (cov b) z ≤ a * energy P (cov b) x + d * energy P (cov b) y
  linarith only [h,h0,congrArg (fun u => u * energy P (cov b) z) had]

end CFMPA.Global

namespace CFMPA.Density
open CFMP7 CFMP7.Cell CFMP7.Realization CFMPA.Global CFMPA.Hessian Set Real

theorem ordinary_iff_angle {x : Six} (hx : ∀ i, 0 < x i) (i : Fin 6) :
    Ordinary (shape x hx) ↔ angle x i ∈ Ioo 0 π := by
  rw [Local.angle_iff_disc hx]
  unfold Ordinary edge
  simp only [shape, if_neg (by decide : (0 : Idx) ≠ 1), if_neg (by decide : (0 : Idx) ≠ 2),
    if_neg (by decide : (0 : Idx) ≠ 3), if_neg (by decide : (1 : Idx) ≠ 2),
    if_neg (by decide : (1 : Idx) ≠ 3), if_neg (by decide : (2 : Idx) ≠ 3), neg_neg]
  rfl

theorem ordinary_iff_domain {x : Six} (hx : ∀ i, 0 < x i) :
    Ordinary (shape x hx) ↔ x ∈ domain :=
  ⟨fun h => ⟨hx,fun i => (ordinary_iff_angle hx i).mp h⟩,ordinary_shape⟩

end CFMPA.Density
