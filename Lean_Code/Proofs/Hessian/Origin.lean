import Lean_Code.Proofs.Hessian.Nonsingular

/-!
The arccosine expression is singular at zero. On the acute ordinary locus
the sine formula instead gives a smooth germ through zero, with derivative
the identity. Thus arbitrarily small regular tetrahedra supply a base point
for the continuation of positive definiteness.
-/
noncomputable section
namespace CFMPA.Hessian
open CFMP7 CFMP7.Cell CFMPA.Global Real Set Filter Topology

private def coord (i : Fin 6) (L : Six) (k : Fin 6) := cosh (L (Slot.perm (Flags.pick i) k))

private def disc (i : Fin 6) (L : Six) : ℝ :=
  let v := coord i L
  Gram.delta (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

private def rad (i : Fin 6) (L : Six) : ℝ :=
  let v := coord i L
  Gram.face (v 0) (v 1) (v 3) * Gram.face (v 0) (v 2) (v 4)

private def factor (i : Fin 6) (L : Six) := √(disc i L) / √(rad i L)

private def germ (L : Six) (i : Fin 6) := arcsin (sinh (L i) * factor i L)

private theorem disc_zero (i : Fin 6) : disc i 0 = 16 := by
  norm_num [disc, coord, Gram.delta]

private theorem rad_zero (i : Fin 6) : rad i 0 = 16 := by
  norm_num [rad, coord, Gram.face]

private theorem factor_zero (i : Fin 6) : factor i 0 = 1 := by
  rw [factor, disc_zero, rad_zero, div_self (by positivity)]

private theorem disc_smooth (i : Fin 6) : ContDiffAt ℝ 1 (disc i) 0 := by
  unfold disc coord Gram.delta
  simp only [Real.cosh_eq]
  fun_prop

private theorem factor_smooth (i : Fin 6) : ContDiffAt ℝ 1 (factor i) 0 := by
  have hr : ContDiffAt ℝ 1 (rad i) 0 := by
    unfold rad coord Gram.face
    simp only [Real.cosh_eq]
    fun_prop
  have hp : 0 < rad i 0 := by rw [rad_zero]; norm_num
  exact ((disc_smooth i).sqrt (by rw [disc_zero]; norm_num)).div
    (hr.sqrt hp.ne') (sqrt_pos.mpr hp).ne'

private theorem germ_smooth : ContDiffAt ℝ 1 germ 0 := by
  apply contDiffAt_pi.mpr
  intro i
  have h : ContDiffAt ℝ 1 (fun L : Six => sinh (L i)) 0 := by
    simp only [Real.sinh_eq]
    fun_prop
  apply ContDiffAt.comp (g := arcsin) (f := fun L : Six => sinh (L i) * factor i L)
  · apply Real.contDiffAt_arcsin <;> norm_num
  · exact h.mul (factor_smooth i)

private theorem germ_id (v : Six) : fderiv ℝ germ 0 v = v := by
  have hh := (germ_smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hv := line_deriv 0 v
  have hw := hh.comp_hasDerivAt_of_eq 0 hv (by simp)
  funext i
  apply (hasDerivAt_pi.mp hw i).unique
  have h₁ : HasDerivAt (fun t : ℝ => sinh (((0 : Six) + t • v) i)) (v i) 0 := by
    simpa using (sh_deriv (((0 : Six) + (0 : ℝ) • v) i)).comp 0 (hasDerivAt_pi.mp hv i)
  have h₂ := ((factor_smooth i).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hv (by simp)
  have h₃ := h₁.mul h₂
  have h₄ := (Real.hasDerivAt_arcsin (x := sinh (((0 : Six) + (0 : ℝ) • v) i) *
    factor i ((0 : Six) + (0 : ℝ) • v)) (by simp) (by simp)).comp 0 h₃
  simpa [Function.comp_def, germ, factor_zero] using h₄

private theorem acute_eq (L : Six) (h : L ∈ domain) (hs : ∀ i, angle L i < π/2) :
    germ L = angle L := by
  funext i
  have h0 : coord i L 0 = cosh (L i) := by rw [coord, base_zero]
  have hp : 1 < coord i L 0 := by rw [h0]; exact ch_gt (h.1 i)
  have hb (j) : 1 ≤ coord i L j := ch_ge _
  have hd : 0 < disc i L :=
    delta_of_angle hp (hb 1) (hb 2) (hb 3) (hb 4) (h.2 i)
  have hh : sin (angle L i) = √((coord i L 0)^2 - 1) * √(disc i L) / √(rad i L) :=
    Gram.sin_angle hp.le (hb 1) (hb 2) (hb 3) (hb 4) hd.le
  rw [h0, ← Real.sinh_sq, sqrt_sq (sh_pos (h.1 i)).le, mul_div_assoc] at hh
  unfold germ factor
  rw [← hh]
  exact Real.arcsin_sin ((neg_nonpos.mpr (half_pos pi_pos).le).trans (h.2 i).1.le)
    (hs i).le

private def acute : Set Six := {L | ∀ i, angle L i < π / 2}

private theorem acute_open : IsOpen acute := by
  simp only [acute, setOf_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt ((continuous_apply i).comp angle_cont)
    continuous_const)

private theorem zero_acute : (0 : Six) ∈ acute := by
  intro i
  have he : angle 0 i = 0 := by
    simpa [angle] using Gram.angle_zero 1 1 1 1 1 le_rfl le_rfl le_rfl le_rfl
  rw [he]
  exact half_pos pi_pos

theorem positive_start_of_open
    (ho : IsOpen {J : Six →L[ℝ] Six | ∀ v, v ≠ 0 → 0 < ∑ i, v i * J v i}) :
    ∃ L ∈ domain, ∀ v, v ≠ 0 → 0 < ∑ i, v i * fderiv ℝ angle L v i := by
  have hi : ∀ v, v ≠ 0 → 0 < ∑ i, v i * fderiv ℝ germ 0 v i := by
    intro v hv
    rw [germ_id]
    obtain ⟨i, h⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr h⟩
  have hn : ∀ᶠ L : Six in 𝓝 0, ∀ v, v ≠ 0 → 0 < ∑ i, v i * fderiv ℝ germ L v i :=
    (germ_smooth.continuousAt_fderiv (by norm_num)).preimage_mem_nhds (ho.mem_nhds hi)
  have hd : ∀ᶠ L : Six in 𝓝 0, ∀ i, 0 < disc i L :=
    eventually_all.mpr fun i => continuousAt_const.eventually_lt (disc_smooth i).continuousAt
      (by rw [disc_zero]; norm_num)
  have hx : Tendsto (fun t : ℝ => fun _ : Fin 6 => t) (𝓝[>] 0) (𝓝 (0 : Six)) :=
    (show Continuous (fun t : ℝ => fun _ : Fin 6 => t) by fun_prop).continuousWithinAt
  obtain ⟨t, ht, hg, hd', ha⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (hx.eventually
    (hn.and (hd.and (acute_open.eventually_mem zero_acute))))).exists
  let L : Six := fun _ => t
  have hL : L ∈ domain := by
    refine ⟨fun _ => ht, fun i => ?_⟩
    exact Gram.angle_mem (ch_gt ht) (ch_ge t) (ch_ge t) (ch_ge t) (ch_ge t) (hd' i)
  have hEq : germ =ᶠ[𝓝 L] angle := by
    filter_upwards [open_domain.eventually_mem hL, acute_open.eventually_mem ha] with K hK hA
    exact acute_eq K hK hA
  refine ⟨L, hL, ?_⟩
  rw [← hEq.fderiv_eq (𝕜 := ℝ)]
  exact hg

end CFMPA.Hessian

namespace CFMPA.Hessian
open CFMP7 CFMP7.Cell CFMPA.Global Real Set Filter Topology

theorem smooth_extension :
    ∃ g : Six → Six, ContDiffAt ℝ 1 g 0 ∧ (∀ v, fderiv ℝ g 0 v = v) ∧
      (∀ᶠ L : Six in 𝓝 0, (∀ i, 0 < L i) → g L = angle L) ∧
      (∀ i L, L i = 0 → g L i = 0) := by
  refine ⟨germ, germ_smooth, germ_id, ?_, ?_⟩
  · have hd : ∀ᶠ L : Six in 𝓝 0, ∀ i, 0 < disc i L :=
      eventually_all.mpr fun i => continuousAt_const.eventually_lt (disc_smooth i).continuousAt
        (by rw [disc_zero]; norm_num)
    filter_upwards [hd, acute_open.eventually_mem zero_acute] with L h hA
    intro hp
    apply acute_eq L _ hA
    exact ⟨hp, fun i => Gram.angle_mem (ch_gt (hp _)) (ch_ge _) (ch_ge _)
      (ch_ge _) (ch_ge _) (h i)⟩
  · intro i L h
    simp [germ, h]
end CFMPA.Hessian
