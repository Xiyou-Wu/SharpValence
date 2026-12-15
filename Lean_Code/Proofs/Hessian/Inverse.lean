import Lean_Code.Proofs.Hessian.Correction

/-!
R2 §9: solve the inverse problem in squared coordinates. This bypasses
the separate division of multivariate odd analytic germs.
-/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global
open scoped ContDiff

private theorem analytic_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (ha : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hd : ∀ v, fderiv ℝ f 0 v = v) :
    ∃ r : E → E, AnalyticAt ℝ r 0 ∧ r 0 = 0 ∧ ∀ᶠ y in 𝓝 0, f (r y) = y := by
  let i := ContinuousLinearEquiv.refl ℝ E
  have he : fderiv ℝ f 0 = i.toContinuousLinearMap := by ext v; exact hd v
  have hf : HasStrictFDerivAt f i.toContinuousLinearMap 0 := he ▸ ha.hasStrictFDerivAt
  let R : OpenPartialHomeomorph E E := hf.toOpenPartialHomeomorph f
  have hx : (0 : E) ∈ R.source := hf.mem_toOpenPartialHomeomorph_source
  have hr : R (0 : E) = 0 := h0
  have h : AnalyticAt ℝ R.symm (R 0) := by
    obtain ⟨p,hp⟩ := ha
    apply (R.hasFPowerSeriesAt_symm hx hp (i := i) ?_).analyticAt
    simp [← he,hp.fderiv_eq]
  refine ⟨R.symm, by rwa [hr] at h, ?_, ?_⟩
  · simpa only [hr] using R.left_inv hx
  · simpa only [h0] using hf.eventually_right_inverse

section general
variable {ι : Type} [Fintype ι]
private abbrev X (ι : Type) := ι → ℝ

theorem analytic_weight_inverse (H : ι → X ι → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (H i) 0) (h0 : ∀ i, H i 0 = 1) :
    ∃ g : X ι → X ι, AnalyticAt ℝ g 0 ∧ g 0 = 1 ∧
      ∀ᶠ y in 𝓝 0, ∀ i, g y i * H i (fun j => y j * (g y j)^2) = 1 := by
  let f (z : X ι) (i : ι) := z i * (H i z)^2
  have hf : AnalyticAt ℝ f 0 := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro i
    exact (show ContDiffAt ℝ ω (fun z : X ι => z i) 0 by fun_prop).mul
      ((ha i).contDiffAt.pow 2)
  have he : f 0 = 0 := by ext; simp [f]
  have hid (v : X ι) : fderiv ℝ f 0 v = v := by
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have hh := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
    funext i
    apply (hasDerivAt_pi.mp hh i).unique
    have h := (ha i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
    simpa [f, Function.comp_def,h0] using ((hasDerivAt_pi.mp hv i).mul (h.pow 2))
  obtain ⟨r, hr, hr0, heq⟩ := analytic_inverse hf he hid
  let g (y : X ι) (i : ι) := (H i (r y))⁻¹
  have hcomp (i : ι) : AnalyticAt ℝ (fun y => H i (r y)) 0 :=
    (show AnalyticAt ℝ (H i) (r 0) by rw [hr0]; exact ha i).comp hr
  have hn : ∀ᶠ y in 𝓝 0, ∀ i, H i (r y) ≠ 0 :=
    eventually_all.mpr fun i => (hcomp i).continuousAt.eventually_ne (by simp [hr0,h0])
  refine ⟨g,?_,?_,?_⟩
  · apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro i
    exact ((hcomp i).inv (hn.self_of_nhds i)).contDiffAt
  · ext; simp [g,hr0,h0]
  · filter_upwards [heq,hn] with y heq hn i
    have eq : (fun j => y j * (g y j)^2) = r y := by
      funext j
      have hy : r y j * H j (r y)^2 = y j := congrFun heq j
      change y j * ((H j (r y))⁻¹)^2 = _
      rw [inv_pow, ← hy, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hn j)),mul_one]
    rw [eq]
    exact inv_mul_cancel₀ (hn i)
end general

def reorder (i : Fin 6) (y : Six) : Six := fun j => y (Slot.perm (Flags.pick i) j)
def H (i : Fin 6) (y : Six) := ratio (reorder i y)

@[simp] theorem reorder_zero (i) : reorder i 0 = 0 := rfl
@[simp] theorem H_zero (i) : H i 0 = 1 := ratio_zero

theorem H_analytic (i) : AnalyticAt ℝ (H i) 0 := by
  have hr : ContDiffAt ℝ ω (reorder i) 0 := by unfold reorder; fun_prop
  exact (show AnalyticAt ℝ ratio (reorder i 0) from ratio_analytic).comp hr.analyticAt

theorem H_realizes : ∀ᶠ L : Six in 𝓝 0, (∀ i, 0 < L i) →
    ∀ i, angle L i = L i * H i (Y L) := by
  have h (i) : Tendsto (reorder i) (𝓝 0) (𝓝 0) :=
    (show Continuous (reorder i) by unfold reorder; fun_prop).tendsto 0
  have he := eventually_all.mpr (fun i => (h i).eventually ratio_realizes)
  filter_upwards [he] with L hh hp i
  have hs := (div_eq_iff (hp (Slot.perm (Flags.pick i) 0)).ne').mp (hh i (hp _))
  rw [base_zero,mul_comm] at hs
  exact hs

end CFMPA.Hessian
