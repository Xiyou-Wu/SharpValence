import Lean_Code.Proofs.Volume.Taylor
import Lean_Code.Proofs.Volume.Qua
import Lean_Code.Proofs.Hessian.Trial
import Lean_Code.Proofs.Global.Potential

/-! R2 §9: use β itself as the upper trial length. The supporting plane
at β costs only sixth order at the independent minimizer. -/
noncomputable section
namespace CFMPA.Volume
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global Set

def poly (v : ℝ) (β : Six) := v - sq β/4 + Q β

def sixth (β : Six) := ∑ i, β i ^ 6

theorem norm6 {β : Six} (hp : ∀ i, 0 < β i) : ‖β‖^6 ≤ sixth β := by
  obtain ⟨i,hi,hu⟩ := Finset.exists_max_image (Finset.univ : Finset I) β Finset.univ_nonempty
  have hn : ‖β‖ ≤ β i := (pi_norm_le_iff_of_nonneg (hp i).le).mpr fun j => by
    rw [Real.norm_eq_abs,abs_of_pos (hp j)]
    exact hu j (Finset.mem_univ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 6).trans
    (Finset.single_le_sum (f:=fun i => β i ^ 6) (fun j _ => by positivity) hi)

theorem obj_support (b : ℝ) {x y : Six} (hx : x ∈ orthant) (hy : y ∈ orthant) :
    (∑ i, (y i - x i) * (angle x i - x i)) ≤
      2 * (obj (cov b) x y - obj (cov b) x x) := by
  have h := cov_support b hx hy
  rw [angleForm_apply] at h
  simp only [Pi.sub_apply] at h
  unfold obj
  simp only [mul_sub,Finset.sum_sub_distrib,sub_mul] at *
  linarith

theorem trial_estimates : ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
    ∀ (v : ℝ) (β : Six), (∀ i, 0 < β i) → ‖β‖ ≤ ρ →
      obj (cov (2*v)) β β ≤ poly v β + K*sixth β ∧
      ∀ y : Six, (∀ i, 0 ≤ y i) → poly v β - K*sixth β ≤ obj (cov (2*v)) β y := by
  obtain ⟨ρ,B,hρ,hB,h⟩ := taylor_exists
  obtain ⟨C,δ,hC,hδ,hm⟩ := Hessian.minus_cubic
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp Hessian.minus_solution
  let K := 3*B+3*C*(B+1)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨min (min ρ 1) (min δ ε),K,by positivity,hk,?_⟩
  intro v β hp hb
  obtain ⟨hh,hj⟩ := le_min_iff.mp hb
  obtain ⟨hr,hr₁⟩ := le_min_iff.mp hh
  obtain ⟨hd,hs⟩ := le_min_iff.mp hj
  obtain ⟨hp',ha,_⟩ := he (show β ∈ Metric.closedBall 0 ε by simpa using hs) hp
  have hβ (i) : β i ≤ ‖β‖ := (le_abs_self _).trans (norm_le_pi_norm β i)
  have hn := (hp 0).trans_le (hβ 0)
  have h₀ : |obj (cov (2*v)) β β - poly v β| ≤ 3*B*‖β‖^6 := by
    have hu := cov_expansion (cov_cont (2*v)).continuousOn (cov_deriv (2*v)) h hn hr hp hβ
    rw [cov_zero] at hu
    unfold obj poly
    rw [show (∑ i, β i * β i) = sq β by simp [sq,pow_two]]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu]
  have h₁ := mul_le_mul_of_nonneg_left (norm6 hp) hk.le
  unfold K at h₁ ⊢
  constructor
  · linarith only [(abs_le.mp h₀).2,h₁,show 0 ≤ 3*C*(B+1)*‖β‖^6 by positivity]
  intro y hy
  have hl := obj_min (cov_convex (2*v)) (cov_deriv (2*v)) hp' hy ha
  have ht := obj_support (2*v) (x:=β) (y:=Hessian.minus β)
    (fun i => (hp i).le) (fun i => (hp' i).le)
  have hlim (i : I) : -(C*(B+1)*‖β‖^6) ≤ (Hessian.minus β i - β i) * (angle β i - β i) := by
    have ht' := mul_le_mul (hm β hd i) (angle_cubic h hB hn hr₁ hr hp hβ i)
      (abs_nonneg _) (by positivity)
    rw [← abs_mul] at ht'
    linarith only [(abs_le.mp ht').1]
  have hx := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hlim i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,I,nsmul_eq_mul,Nat.cast_ofNat] at hx
  linarith only [(abs_le.mp h₀).1,hl,ht,hx,h₁]

end CFMPA.Volume
