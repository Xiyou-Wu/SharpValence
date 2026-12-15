import Lean_Code.Proofs.Volume.Regular

/-! R2, proposition disagreement. Orthogonal projection onto compatible
lengths, with all fibre multiplicities, and transfer of local estimates. -/
noncomputable section
namespace CFMPA.Volume
open Real Set CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Local CFMPA.Global
open scoped Classical

variable {T : Type} [Fintype T] (P : Pairing T)

def freeLen (t : T) := Hessian.invLength (beta P t)

def avgLen := mean P (fun s => freeLen P s.1 s.2)

def discrepancy (L : Edge P → ℝ) :=
  ∑ t, sq (pull P L t - freeLen P t)

def S := discrepancy P (avgLen P)

theorem freeLen_pos (sev : Seven P) (t : T) (i : I) : 0 < freeLen P t i :=
  Hessian.invLength_pos (cube_of_pos7 (beta_pos7 P sev t)) i

theorem avgLen_pos (sev : Seven P) (e : Edge P) : 0 < avgLen P e := by
  apply div_pos _ (deg_pos P e)
  apply Finset.sum_pos (fun s _ => freeLen_pos P sev s.1 s.2)
  exact Finset.card_pos.mp (degree_pos P e)

theorem avgLen_upper {r : ℝ} (h : ∀ t i, freeLen P t i ≤ r) (e : Edge P) : avgLen P e ≤ r := by
  unfold avgLen mean
  rw [div_le_iff₀ (deg_pos P e),mul_comm]
  apply le_trans (Finset.sum_le_sum (g:=fun _ => r) (fun s _ => h s.1 s.2))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_rfl

theorem centred (e : Edge P) :
    (∑ s ∈ slots P e, (avgLen P (read P s) - freeLen P s.1 s.2)) = 0 := by
  rw [Finset.sum_sub_distrib,
    Finset.sum_congr (s₁:=slots P e) rfl (f:=fun s => avgLen P (read P s))
      (g:=fun _ => avgLen P e) (fun s h => congrArg (avgLen P) (Finset.mem_filter.mp h).2),
    Finset.sum_const,nsmul_eq_mul]
  change (degree P e : ℝ) * avgLen P e - _ = 0
  rw [avgLen,mean,mul_div_cancel₀ _ (deg_pos P e).ne',sub_self]

variable [Fintype (Edge P)]

theorem variance_total (L : Edge P → ℝ) :
    discrepancy P L = S P + ∑ e, (degree P e : ℝ)*(L e-avgLen P e)^2 := by
  let U := avgLen P
  let w (s : SlotAt T) := U (read P s) - freeLen P s.1 s.2
  have hc : (∑ t, ∑ i, pull P (L-U) t i * w (t,i)) = 0 := by
    rw [sum_slots P (L-U) w]
    exact Finset.sum_eq_zero fun e _ => by rw [show (∑ s ∈ slots P e, w s) = 0 from centred P e,mul_zero]
  rw [← occurrences P (fun e => (L e - avgLen P e)^2), ← add_zero (S P + _),← mul_zero (2:ℝ),← hc]
  simp only [S,discrepancy,sq,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [pull,Pi.sub_apply,w,U]
  ring

theorem discrepancy_min (L : Edge P → ℝ) : S P ≤ discrepancy P L := by
  rw [variance_total]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))

def loss (v : ℝ) (L : Edge P → ℝ) := energy P (cov (2*v)) L / 2 - ∑ t, vol (F v) (beta P t)

def localLoss (v : ℝ) (t : T) (y : Six) :=
  obj (cov (2*v)) (beta P t) y - obj (cov (2*v)) (beta P t) (freeLen P t)

theorem loss_total (v : ℝ) (sev : Seven P) (L : Edge P → ℝ) :
    loss P v L = ∑ t, localLoss P v t (pull P L t) := by
  simp only [loss,localLoss,Finset.sum_sub_distrib,obj_total]
  congr 1
  exact Finset.sum_congr rfl fun t _ => (legendre_value v _ (beta_pos7 P sev t)).2.2.symm

theorem disagreement (v : ℝ) (sev : Seven P) {L : Edge P → ℝ} (he : Equations P L)
    {c C : ℝ} (hc : 0 ≤ c)
    (hl : ∀ t, c*sq (pull P L t-freeLen P t) ≤ localLoss P v t (pull P L t))
    (hu : ∀ t, localLoss P v t (pull P (avgLen P) t) ≤ C*sq (pull P (avgLen P) t-freeLen P t)) :
    c*S P ≤ loss P v L ∧ loss P v L ≤ C*S P := by
  have hm := energy_min P (cov_convex (2*v)) (cov_deriv (2*v)) he.1 he.2
    (avgLen P) (fun i => (avgLen_pos P sev i).le)
  constructor
  · apply (mul_le_mul_of_nonneg_left (discrepancy_min P L) hc).trans
    rw [loss_total P v sev,discrepancy,Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => hl t)
  · apply le_trans (b:=loss P v (avgLen P)) (by unfold loss; linarith only [hm])
    rw [loss_total P v sev,S,discrepancy,Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => hu t)

end CFMPA.Volume
