import Lean_Code.Proofs.Local.Germ

/-! R2 §9. Differentiate the independent minimum in squared angle
coordinates. The variations of the minimizing lengths cancel. -/
noncomputable section
namespace CFMPA.Variance
open CFMPA.Hessian CFMP7 CFMP7.Cell Set Real Filter Topology Metric CFMPA.Global

def rootVec (y : Six) := fun i => Real.sqrt (y i)
def value (v : ℝ) (y : Six) :=
  Volume.obj (cov (2*v)) (rootVec y) (minus (rootVec y))
def gap (v : ℝ) (y : Six) := value v y - (∑ i, value v (diag (y i)))/6

def Regular (y : Six) : Prop :=
  (∀ i, 0 < minus (rootVec y) i) ∧ angle (minus (rootVec y)) = rootVec y ∧
  DifferentiableAt ℝ minus (rootVec y) ∧
  (∀ i j, g (diag (y i)) j = g (diag (y i)) i)

theorem regular_small : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ y : Six, ‖y‖ ≤ ρ → (∀ i, 0 < y i) → Regular y := by
  have hc : Continuous rootVec := by unfold rootVec; fun_prop
  have hn : Tendsto rootVec (𝓝 0) (𝓝 0) := by
    simpa [show rootVec 0 = 0 by ext; simp [rootVec]] using hc.tendsto 0
  have hd := (minus_analytic.contDiffAt (n := 1)).eventually (by norm_num)
  have he : ∀ᶠ β : Six in 𝓝 0, ∀ i, 0 < β i →
      minus (diag (β i)) = diag (regular (β i)) := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun β : Six => β i) (𝓝 0) (𝓝 0) := (continuous_apply i).tendsto 0
    exact (ht.eventually minus_diag).mono fun _ h h' => (h h').1
  obtain ⟨ρ,hρ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hn.eventually (minus_solution.and (hd.and he)))
  refine ⟨ρ,hρ,fun y hy hp => ?_⟩
  obtain ⟨hs,hd',he'⟩ := h (show y ∈ closedBall (0 : Six) ρ by simpa using hy)
  have hr (i) : 0 < rootVec y i := sqrt_pos.mpr (hp i)
  refine ⟨(hs hr).1,(hs hr).2.1,hd'.differentiableAt (by norm_num),fun i j => ?_⟩
  have hh : minus (diag (rootVec y i)) j = minus (diag (rootVec y i)) i := by
    rw [he' i (hr i)]
    rfl
  have hY : Y (diag (rootVec y i)) = diag (y i) :=
    funext fun _ => Real.sq_sqrt (hp i).le
  simp only [minus,hY] at hh
  exact mul_left_cancel₀ (hr i).ne' hh

theorem d_value (v : ℝ) {p : ℝ → Six} {q : Six} {t : ℝ}
    (hd : HasDerivAt p q t) (hp : ∀ i, 0 < p t i) (hr : Regular (p t)) :
    HasDerivAt (fun s => value v (p s)) (-(∑ i, q i * g (p t) i)/4) t := by
  let β := rootVec ∘ p
  let b := fun i => q i / (2 * β t i)
  have hb : HasDerivAt β b t := hasDerivAt_pi.mpr fun i =>
    (hasDerivAt_pi.mp hd i).sqrt (hp i).ne'
  let X := minus ∘ β
  let w := fderiv ℝ minus (β t) b
  have hx : HasDerivAt X w t := hr.2.2.1.hasFDerivAt.comp_hasDerivAt t hb
  have hc := (cov_deriv (2*v) (X t) hr.1).comp_hasDerivAt t hx
  have hs : HasDerivAt (fun s => ∑ i, X s i * β s i)
      (∑ i, (w i * β t i + X t i * b i)) t :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hb i)
  have ha : angle (X t) = β t := hr.2.1
  rw [angleForm_apply,ha] at hc
  have hy : Y (β t) = p t := funext fun i => Real.sq_sqrt (hp i).le
  have hterm (i) : X t i * b i = q i * g (p t) i / 2 := by
    have hi : 0 < β t i := sqrt_pos.mpr (hp i)
    change β t i * g (Y (β t)) i * (q i / (2 * β t i)) = _
    rw [hy]
    field_simp
  have h := (hc.sub hs).div_const 2
  simp only [hterm,Finset.sum_add_distrib,← Finset.sum_div] at h
  convert h using 1
  ring

theorem d_gap (v : ℝ) {p : ℝ → Six} {q : Six} {t : ℝ}
    (hd : HasDerivAt p q t) (hp : ∀ i, 0 < p t i) (hr : Regular (p t))
    (hrd : ∀ i, Regular (diag (p t i))) :
    HasDerivAt (fun s => gap v (p s))
      (-(∑ i, q i * (g (p t) i - g (diag (p t i)) i))/4) t := by
  have hx (i : Fin 6) : HasDerivAt (fun s => value v (diag (p s i)))
      (-(6 * (q i * g (diag (p t i)) i))/4) t := by
    have he : HasDerivAt (fun s => diag (p s i)) (diag (q i)) t :=
      hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hd i
    have h := d_value v he (fun _ => hp i) (hrd i)
    simpa [show ∀ j, g (diag (p t i)) j = g (diag (p t i)) i from hr.2.2.2 i,diag] using h
  have hh := (d_value v hd hp hr).sub ((HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => hx i)).div_const 6)
  convert hh using 1
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

end CFMPA.Variance
