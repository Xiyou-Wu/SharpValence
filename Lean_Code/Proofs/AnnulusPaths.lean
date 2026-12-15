import Lean_Code.Proofs.AnnulusTravel

/-! R2 L1385–1398. Add all the paths. Each perturbation is performed
only on the two designated portions of mass μ. -/
noncomputable section
namespace CFMPA.Annulus.Flow
open CFMPA.Quant Finset Real
open scoped Classical
variable {J U I B : Type} [Fintype I] [Fintype U] [Fintype J]
variable {F : Flow J U I B} {L γ : ℝ} {h T : J → ℝ} {z : J → ℂ} {d t : B → ℝ} {a : B → ℂ}

theorem count_sum (F : Flow J U I B) (x : J → ℝ) :
    (∑ j, F.count j*x j) = ∑ i, ∑ k, x (F.endpt i k) := by
  simp only [count,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [ite_mul]

def payoff (F : Flow J U I B) (L γ : ℝ) (h T : J → ℝ) (z : J → ℂ) (s : Bool) :=
  (∑ j, F.mass s j*(along L s (T j)-h j)) +
  F.μ * ∑ i, ∑ k, (γ*spread (h (F.endpt i k)) +
    (1-lam γ (F.direction T z) s k i)*h (F.endpt i k))

variable (H : Travel F L h T z d t a)
include H in
theorem Travel.coloured (hg : 0 ≤ γ) (s : Bool) (i : I) :
    Pay d (fun v =>
      (∑ _k : Bool, F.μ * F.enter s (F.apex s i) v) +
      ∑ k, lam γ (F.direction T z) s k i * F.bc s i k v)
      (F.μ * ∑ k, (along L s (T (F.endpt i k)) + γ*spread (h (F.endpt i k)) -
        lam γ (F.direction T z) s k i*h (F.endpt i k))) := by
  let u := F.apex s i
  let j := F.endpt i
  let l := fun k => lam γ (F.direction T z) s k i
  have P (k) := H.legs s u (j k) (.inr ⟨i,k,rfl,rfl⟩)
  have Q (k) := (P k).1.add ((P k).2.mul (show 0 ≤ l k from sqrt_nonneg _))
  apply ((Pay.total Q).mul F.hμ.le).change
  · intro v
    rw [sum_add_distrib,mul_add,mul_sum,mul_sum]
    apply congrArg (_ + ·)
    exact sum_congr rfl fun k _ => mul_left_comm _ _ _
  apply mul_le_mul_of_nonneg_left _ F.hμ.le
  have hv := H.perturb hg s i
  dsimp only at hv
  simp only [mul_sub,← add_sub_assoc,sum_sub_distrib]
  exact sub_le_sub hv le_rfl

include H in
theorem Travel.side (hg : 0 ≤ γ) (s : Bool) :
    Pay d (fun v => F.b0 s v + ∑ i, ∑ k, lam γ (F.direction T z) s k i * F.bc s i k v)
      (F.payoff L γ h T z s) := by
  have hw (u) := Pay.total (H.white s u)
  have hc := Pay.total (H.coloured hg s)
  apply ((Pay.total hw).add hc).change
  · intro v; rw [sum_add_distrib,b0,add_assoc]
  unfold payoff mass
  simp only [add_mul,sum_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset U))]
  simp only [sub_mul,one_mul,sum_add_distrib,sum_sub_distrib]
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,count_sum]
  exact le_of_eq (by ring)

theorem lam_sum (hg : 0 ≤ γ) (r : I → ℝ) (hr : ∀ i, |r i| ≤ 1)
    (i : I) (k : Bool) :
    lam γ r true k i + lam γ r false k i ≤ 2*√(1+γ^2) := by
  have hh := (weights hg (hr i)).2.2.2
  cases k
  · exact (add_comm _ _).trans_le hh
  exact hh

end CFMPA.Annulus.Flow
