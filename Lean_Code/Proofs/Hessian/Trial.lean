import Lean_Code.Proofs.Hessian.Inverse
import Lean_Code.Proofs.Global.Rigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! R2 §9: unconstrained inverse and diagonal test lengths. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global
open scoped ContDiff

def g : Six → Six := (analytic_weight_inverse H H_analytic H_zero).choose
theorem g_analytic : AnalyticAt ℝ g 0 :=
  (analytic_weight_inverse H H_analytic H_zero).choose_spec.1
@[simp] theorem g_zero : g 0 = 1 :=
  (analytic_weight_inverse H H_analytic H_zero).choose_spec.2.1
theorem g_eq : ∀ᶠ y : Six in 𝓝 0, ∀ i, g y i * H i (fun j => y j * (g y j)^2) = 1 :=
  (analytic_weight_inverse H H_analytic H_zero).choose_spec.2.2

def minus (β : Six) (i : Fin 6) := β i * g (Y β) i
def diag (t : ℝ) : Six := fun _ => t
def regular (t : ℝ) := minus (diag t) 0
def plus (β : Six) (i : Fin 6) := regular (β i)

@[simp] theorem minus_zero : minus 0 = 0 := by ext; simp [minus]

theorem minus_analytic : AnalyticAt ℝ minus 0 := by
  have hh : ContDiffAt ℝ ω (g ∘ Y) 0 :=
    (show ContDiffAt ℝ ω g (Y 0) by rw [Y_zero]; exact g_analytic.contDiffAt).comp
      0 (show ContDiffAt ℝ ω Y 0 by unfold Y; fun_prop)
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  exact (show ContDiffAt ℝ ω (fun β : Six => β i) 0 by fun_prop).mul (contDiffAt_pi.mp hh i)

theorem plus_analytic : AnalyticAt ℝ plus 0 := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  let d := fun β : Six => diag (β i)
  have hc : ContDiffAt ℝ ω (minus ∘ d) 0 :=
    (show ContDiffAt ℝ ω minus (d 0) from minus_analytic.contDiffAt).comp
      0 (show ContDiffAt ℝ ω d 0 by unfold d diag; fun_prop)
  exact contDiffAt_pi.mp hc 0

theorem minus_solution : ∀ᶠ β : Six in 𝓝 0, (∀ i, 0 < β i) →
    (∀ i, 0 < minus β i) ∧ angle (minus β) = β ∧ minus β ∈ domain := by
  have hy : Tendsto Y (𝓝 0) (𝓝 0) := by simpa using Y_cont.tendsto 0
  have hm : Tendsto minus (𝓝 0) (𝓝 0) := by simpa using minus_analytic.continuousAt.tendsto
  have hg : ∀ᶠ y : Six in 𝓝 0, ∀ i, 0 < g y i :=
    eventually_all.mpr fun i => continuousAt_const.eventually_lt
      ((continuous_apply i).continuousAt.comp g_analytic.continuousAt) (by simp)
  have hb : ∀ᶠ β : Six in 𝓝 0, ∀ i, β i < π :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_lt
      continuousAt_const pi_pos
  filter_upwards [hy.eventually g_eq,hy.eventually hg,hm.eventually H_realizes,hb]
    with β hβ hpos hr hb hp
  have hL (i) : 0 < minus β i := mul_pos (hp i) (hpos i)
  have he : angle (minus β) = β := by
    funext i
    have hh : Y (minus β) = fun j => Y β j * (g (Y β) j)^2 := by ext; simp [Y,minus,mul_pow]
    rw [hr hL,hh,minus,mul_assoc,hβ i,mul_one]
  exact ⟨hL, he, hL, by rw [he]; exact fun i => ⟨hp i,hb i⟩⟩

theorem minus_diag : ∀ᶠ t : ℝ in 𝓝 0, 0 < t →
    minus (diag t) = diag (regular t) ∧ 0 < regular t ∧ angle (diag (regular t)) = diag t := by
  have hd : Tendsto diag (𝓝 0) (𝓝 0) := (show Continuous diag by unfold diag; fun_prop).tendsto 0
  filter_upwards [hd.eventually minus_solution] with t h ht
  obtain ⟨hp,he,ha⟩ := h (fun _ => ht)
  have hall (i) : cosh (minus (diag t) i) = recover (diag t) i := by
    rw [← recover_block _ hp ha.2, he]
  have e : minus (diag t) = diag (regular t) := by
    funext i
    apply Real.cosh_strictMonoOn.injOn (hp i).le (hp 0).le
    change cosh (minus (diag t) i) = cosh (minus (diag t) 0)
    rw [hall,hall]
    rfl
  exact ⟨e, hp 0, e ▸ he⟩

theorem minus_cubic : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ β : Six, ‖β‖ ≤ ρ →
    ∀ i, |minus β i - β i| ≤ C * ‖β‖^3 := by
  obtain ⟨C,hC,h⟩ := g_analytic.differentiableAt.isBigO_sub.exists_pos
  have hy : Tendsto Y (𝓝 0) (𝓝 0) := by simpa using Y_cont.tendsto 0
  obtain ⟨ρ,hρ,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hy.eventually h.bound)
  refine ⟨C,ρ,hC,hρ,?_⟩
  intro β hb i
  have hu : ‖g (Y β) - 1‖ ≤ C * ‖Y β‖ := by
    simpa using hh (show β ∈ Metric.closedBall 0 ρ by simpa using hb)
  have hn (j) : |β j| ≤ ‖β‖ := norm_le_pi_norm β j
  have hs : ‖Y β‖ ≤ ‖β‖^2 := (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun j => by
    rw [Real.norm_eq_abs,Y, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hn j) 2
  have hd : |g (Y β) i - 1| ≤ C * ‖β‖^2 :=
    (norm_le_pi_norm (g (Y β) - 1) i).trans (hu.trans (mul_le_mul_of_nonneg_left hs hC.le))
  rw [minus, ← mul_sub_one, abs_mul]
  exact (mul_le_mul (hn i) hd (abs_nonneg _) (norm_nonneg β)).trans_eq (by ring)

theorem trials_cubic : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ β : Six, ‖β‖ ≤ ρ →
    ∀ i, |minus β i - β i| ≤ C * ‖β‖^3 ∧ |plus β i - β i| ≤ C * ‖β‖^3 := by
  obtain ⟨C,ρ,hC,hρ,h⟩ := minus_cubic
  refine ⟨C,ρ,hC,hρ,?_⟩
  intro β hb i
  have hd : ‖diag (β i)‖ ≤ ‖β‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm β i
  exact ⟨h β hb i, (h _ (hd.trans hb) 0).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd _) hC.le)⟩

end CFMPA.Hessian
