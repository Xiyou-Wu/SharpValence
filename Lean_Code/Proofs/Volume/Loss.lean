import Lean_Code.Proofs.Volume.Quadratic
import Lean_Code.Proofs.Local.Asymptotic

/-! R2, disagreement: constants chosen before the pairing, and relative
error (including the case of zero total disagreement). -/
noncomputable section
namespace CFMPA.Volume
open Real Set Filter Topology CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Local CFMPA.Global

private theorem inv_small : ∃ ρ D : ℝ, 0 < ρ ∧ 2 ≤ D ∧
    ∀ β : Six, Pos7 β → ‖β‖ ≤ ρ → ‖Hessian.invLength β‖ ≤ D*‖β‖ := by
  obtain ⟨C,hC,h⟩ := Hessian.minus_analytic.differentiableAt.isBigO_sub.exists_pos
  obtain ⟨ρ,hρ,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem h.bound Hessian.minus_solution)
  refine ⟨ρ,max C 2,hρ,le_max_right _ _,?_⟩
  intro β hp hb
  obtain ⟨hu,he⟩ := hh (show β ∈ Metric.closedBall 0 ρ by simpa using hb)
  obtain ⟨_,ha,hm⟩ := he (fun i => (hp i).1)
  have heq : Hessian.invLength β = Hessian.minus β :=
    (congrArg Hessian.invLength ha.symm).trans (Hessian.invLength_left _ hm)
  rw [heq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg β))
  simpa using hu

private theorem uniform_sizes : ∃ M D : ℝ, 0 < M ∧ 0 < D ∧
    ∀ {T : Type} [Fintype T] (P : Pairing T) (m : ℝ),
      M ≤ m → (∀ e, m ≤ (degree P e : ℝ)) → Seven P →
      ∀ L, Equations P L → ∀ t,
        ‖pull P L t‖ ≤ D/m ∧ ‖freeLen P t‖ ≤ D/m ∧ ‖pull P (avgLen P) t‖ ≤ D/m := by
  obtain ⟨r,D,hr,hD,hi⟩ := inv_small
  obtain ⟨M,hM,hu⟩ := high_valence_lengths
  have hd : 0 < D := by linarith
  refine ⟨max M (2*π/r),D*(2*π),by positivity,by positivity,?_⟩
  intro T inst P m hm hdeg sev L he t
  obtain ⟨hm₀,hm₁⟩ := max_le_iff.mp hm
  have hp := hM.trans_le hm₀
  have hb (u : T) : ‖beta P u‖ ≤ 2*π/m := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    change ‖ell P (read P (u,i))‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (ell_pos P _),ell]
    exact div_le_div_of_nonneg_left (by positivity) hp (hdeg _)
  have hf (u : T) : ‖freeLen P u‖ ≤ D*(2*π)/m := by
    rw [mul_div_assoc]
    exact (hi _ (beta_pos7 P sev u) (beta_small P hr (fun e => hm₁.trans (hdeg e)) u)).trans
      (mul_le_mul_of_nonneg_left (hb u) hd.le)
  have hl := hu P (fun e => hm₀.trans (hdeg e)) L he
  refine ⟨?_,hf t,?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    change ‖L (read P (t,i))‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (he.1 _),mul_div_assoc]
    apply (hl _).trans
    exact mul_le_mul hD (div_le_div_of_nonneg_left (by positivity) hp (hdeg _))
      (ell_pos P _).le hd.le
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    change ‖avgLen P (read P (t,i))‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (avgLen_pos P sev _)]
    exact avgLen_upper P (fun u j =>
      (le_abs_self _).trans ((norm_le_pi_norm _ j).trans (hf u))) _

theorem disagreement_asymptotic : ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)] (m : ℝ),
      M ≤ m → (∀ e, m ≤ (degree P e : ℝ)) → Seven P →
      ∀ L, Equations P L → ∀ v, |loss P v L - S P/4| ≤ C/m^2*S P := by
  obtain ⟨M,D,hM,hD,hu⟩ := uniform_sizes
  obtain ⟨ρ,K,hρ,hK,hq⟩ := quadratic_estimate
  refine ⟨max (max M (D/ρ)) (max 1 (4*K*D^2)),K*D^2,by positivity,by positivity,?_⟩
  intro T inst P inst' m hm hdeg sev L he v
  obtain ⟨ha,hb⟩ := max_le_iff.mp hm
  obtain ⟨hm₀,hm₁⟩ := max_le_iff.mp ha
  obtain ⟨hm₂,hm₃⟩ := max_le_iff.mp hb
  have hp := hM.trans_le hm₀
  have hr : D/m ≤ ρ := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hρ).mp hm₁
  have hc : 0 ≤ 1/4 - K*D^2/m^2 := by
    rw [sub_nonneg,div_le_iff₀ (by positivity : 0 < m^2)]
    nlinarith
  have hl := hu P m hm₀ hdeg sev L he
  have hh (t : T) (y : Six) (hy : ∀ i, 0 < y i) (hn : ‖y‖ ≤ D/m) :
      |localLoss P v t y - sq (y-freeLen P t)/4| ≤ K*D^2/m^2*sq (y-freeLen P t) := by
    have h := hq v (D/m) hr _ y (freeLen_pos P sev t) hy (hl t).2.1 hn
    rw [show angle (freeLen P t) = beta P t from Hessian.invLength_right
        (cube_of_pos7 (beta_pos7 P sev t)),div_pow,← mul_div_assoc] at h
    exact h
  have hlo (t : T) : (1/4-K*D^2/m^2)*sq (pull P L t-freeLen P t) ≤
      localLoss P v t (pull P L t) := by
    linarith only [(abs_le.mp (hh t (pull P L t) (fun i => he.1 (read P (t,i))) (hl t).1)).1]
  have hhi (t : T) : localLoss P v t (pull P (avgLen P) t) ≤
      (1/4+K*D^2/m^2)*sq (pull P (avgLen P) t-freeLen P t) := by
    linarith only [(abs_le.mp (hh t (pull P (avgLen P) t) (fun i => avgLen_pos P sev (read P (t,i))) (hl t).2.2)).2]
  obtain ⟨h₁,h₂⟩ := disagreement P v sev he hc hlo hhi
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end CFMPA.Volume
