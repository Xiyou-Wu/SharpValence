import Lean_Code.Proofs.Volume.Converge
import Lean_Code.Proofs.Hessian.Scale
import Lean_Code.Proofs.Local.Asymptotic
import Lean_Code.Proofs.Global.Gradient

/-! R2 2258–2262, positive cone-angle ray of ordinary blocks. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open Set Filter Topology
open scoped Classical

variable {T : Type} [Fintype T] (P : Pairing T)

def argument (t : ℝ) (e : Edge P) := t^2 * (ell P e)^2
def input (e : Edge P) := (ell P e)^2
def coeff := w P Hessian.ψ (input P)
def ray (t : ℝ) (e : Edge P) :=
  t * ell P e * W P Hessian.ψ (argument P t) e

theorem ray_sum (t : ℝ) (e : Edge P) :
    ray P t e = t * ell P e * ∑' k, coeff P k e * (t^2)^k := by
  unfold ray W argument coeff input
  simp_rw [w_smul]

def Realizes (r : ℝ) := ∀ L : Six, (∀ i, 0 < L i) → (∀ i, L i ≤ r) →
  (∀ i, angle L i ∈ Ioo 0 π) ∧ (∀ i, angle L i = L i * Hessian.H i (Hessian.Y L))

theorem realizes_small : ∃ r : ℝ, 0 < r ∧ Realizes r := by
  obtain ⟨a,ha,ho⟩ := small_ordinary
  obtain ⟨b,hb,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp Hessian.H_realizes
  refine ⟨min a b,lt_min ha hb,fun L hp hl => ⟨ho L hp
    (fun i => (hl i).trans (min_le_left _ _)), hh ?_ hp⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hb.le).mpr fun i => by
    rw [Real.norm_eq_abs,abs_of_pos (hp i)]
    exact (hl i).trans (min_le_right _ _)

theorem ray_solves {δ r t : ℝ} (hd : 0 < δ) (hc : Cauchy Hessian.ψ δ) (hr : Realizes r)
    (hy : ∀ a, input P a ≤ δ/4) (hl : ∀ a, ell P a ≤ r/2) (ht : t ∈ Ioc (0:ℝ) 1)
    (hs : Small P Hessian.ψ (argument P t)) :
    (∀ e, 0 < ray P t e) ∧ (∀ e, theta P (ray P t) e = 2*π*t) ∧
    ∀ s : SlotAt T, dihedral P (Real.cosh ∘ ray P t) s ∈ Ioo 0 π := by
  have hp (e) : 0 < ray P t e := mul_pos (mul_pos ht.1 (ell_pos P e)) (hs.window e).1
  have hb (e) : ray P t e ≤ r := by
    have hu := mul_le_of_le_one_left (ell_pos P e).le ht.2
    exact (mul_le_mul hu (hs.window e).2 (hs.window e).1.le (ell_pos P e).le).trans
      (by linarith only [hl e])
  have hg (a) : argument P t a ≤ δ/4 :=
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hy a)
  let R (s : SlotAt T) := Hessian.H s.2
    (pull P (fun a => argument P t a * W P Hessian.ψ (argument P t) a ^ 2) s.1)
  have he (σ : T) : Hessian.Y (pull P (ray P t) σ) =
      pull P (fun a => argument P t a * W P Hessian.ψ (argument P t) a ^ 2) σ := by
    funext i
    simp only [Hessian.Y,pull,ray,argument,mul_pow]
  have ht' (σ) := hr (pull P (ray P t) σ) (fun _ => hp _) (fun _ => hb _)
  refine ⟨hp,?_,fun s => (ht' s.1).1 s.2⟩
  intro e
  have H (s : SlotAt T) (h : s ∈ slots P e) :
      dihedral P (Real.cosh ∘ ray P t) s = ray P t e * R s := by
    have ha : read P s = e := (Finset.mem_filter.mp h).2
    change angle (pull P (ray P t) s.1) s.2 = _
    rw [(ht' s.1).2 s.2,he]
    simp only [pull,Prod.mk.eta,ha,R]
  have hs' : W P Hessian.ψ (argument P t) e * mean P R e = 1 :=
    hs.solve Hessian.ψ_zero hd hg (fun a => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hc e
  rw [theta,Finset.sum_congr rfl H,← Finset.mul_sum,ray,ell]
  rw [mean,← mul_div_assoc,div_eq_iff (deg_pos P e).ne',one_mul] at hs'
  have ha := deg_pos P e
  rw [mul_assoc (t * _),hs']
  field_simp

variable [Fintype (Edge P)]

theorem tiny {C : ℝ} (hc : 0 < C) (hb : Bounds Hessian.ψ C)
    (hu : ∀ a, C*input P a ≤ 1/4) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Small P Hessian.ψ (argument P t) := by
  have hn (a) : 0 ≤ argument P t a := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ha : C * ‖argument P t‖ ≤ 1/4 := by
    rw [mul_comm,← le_div_iff₀ hc]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hn a),le_div_iff₀ hc,mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)) hc.le).trans (hu a)
  exact fun k e => ((hb P _ hn k).1 e).trans (pow_le_pow_left₀ (by positivity) ha _)

end CFMPA.Volume.Series
