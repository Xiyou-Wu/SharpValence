import Lean_Code.Proofs.Local.TrialGap

/-! R2 Proposition vol:compare. The normalization is the Legendre model,
with an arbitrary regular limit v, matching CFMPA.Volume.volume_expansion. -/
noncomputable section
namespace CFMPA.Variance
open CFMPA.Volume CFMPA.Global CFMP7 CFMP7.Realization CFMP7.Spec
open Set Real Filter Topology Metric

theorem value_eq {β : Six} (v : ℝ) (hp : Pos7 β) (hm : ∀ i, 0 < Hessian.minus β i)
    (he : angle (Hessian.minus β) = β) :
    value v (Hessian.Y β) = vol (F v) β ∧
    obj (cov (2*v)) β (Hessian.minus β) = vol (F v) β := by
  obtain ⟨hl,ha,hv⟩ := legendre_value v β hp
  have hh : rootVec (Hessian.Y β) = β := funext fun i => Real.sqrt_sq (hp i).1.le
  rw [value,hh,← hv]
  have hc := cov_convex (2*v)
  have hd := cov_deriv (2*v)
  have h := le_antisymm (obj_min hc hd hm (fun i => (hl i).le) he)
    (obj_min hc hd hl (fun i => (hm i).le) ha)
  exact ⟨h,h⟩

theorem local_variance :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
    ∀ (v : ℝ) (β : Six), Pos7 β → ‖β‖ ≤ ρ →
      (∀ i, 0 < Hessian.plus β i) ∧
      |vol (F v) β - (∑ i, regular (F v) (β i))/6 - D (Hessian.Y β)/64|
        ≤ C * ‖Hessian.Y β‖ * D (Hessian.Y β) ∧
      obj (cov (2*v)) β (Hessian.plus β) - vol (F v) β
        ≤ C * ‖Hessian.Y β‖ * D (Hessian.Y β) := by
  obtain ⟨B,r,hB,hr,hg⟩ := gap_bound
  obtain ⟨A,s,hA,hs,ht⟩ := trial_gap
  have hy : Tendsto Hessian.Y (𝓝 0) (𝓝 0) := by simpa using Hessian.Y_cont.tendsto 0
  obtain ⟨δ,hδ,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Hessian.minus_solution.and (hy.eventually (closedBall_mem_nhds _ hr)))
  refine ⟨max B A,min δ s,by positivity,by positivity,?_⟩
  intro v β hp hb
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb
  have hv (γ : Six) (hγ : ‖γ‖ ≤ ‖β‖) (hpos : Pos7 γ) := by
    have he := (hh (show γ ∈ closedBall (0 : Six) δ by simpa using hγ.trans hb₁)).1
      (fun i => (hpos i).1)
    exact value_eq v hpos he.1 he.2.1
  have hvd (i : I) : value v (Hessian.diag (Hessian.Y β i)) = regular (F v) (β i) :=
    (hv _ (norm_diag _ i) (fun _ => hp i)).1
  have hr' : ‖Hessian.Y β‖ ≤ r := by
    simpa using (hh (show β ∈ closedBall (0 : Six) δ by simpa using hb₁)).2
  have h₁ := hg v (Hessian.Y β) (fun i => sq_pos_of_pos (hp i).1) hr'
  have h₂ := ht v β (fun i => (hp i).1) hb₂
  simp only [gap,hvd,(hv β le_rfl hp).1] at h₁
  rw [(hv β le_rfl hp).2] at h₂
  refine ⟨h₂.1,h₁.trans ?_,h₂.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _)) (D_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg _)) (D_nonneg _)

/-- The first conclusion bounds the cost of imposing common lengths.
The second is equation (vol:variance), with uniform constants. -/
theorem variance_bound :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
      ∀ {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)],
      (∀ e, M ≤ (degree P e : ℝ)) → ∀ L, Equations P L → ∀ v : ℝ,
      (energy P (cov (2*v)) L / 2 - ∑ t, vol (F v) (beta P t)) ∈
        Icc 0 (C * ∑ t, ‖square P t‖ * D (square P t)) ∧
      |energy P (cov (2*v)) L / 2 - avgReg P (F v) - (∑ t, D (square P t))/64|
        ≤ C * ∑ t, ‖square P t‖ * D (square P t) := by
  obtain ⟨B,r,hB,hr,hg⟩ := local_variance
  refine ⟨max 7 (2*π/r),2*B,by positivity,by positivity,?_⟩
  intro T inst P inst' hd L he v
  have hs : Seven P := fun e => by exact_mod_cast (max_le_iff.mp (hd e)).1
  have h (t) := hg v (beta P t) (beta_pos7 P hs t)
    (beta_small P hr (fun e => (max_le_iff.mp (hd e)).2) t)
  let K := Hessian.regular ∘ Local.ell P
  have hk (e) : 0 ≤ K e := by
    obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
    exact ((h t).1 i).le
  have hm := energy_min P (cov_convex (2*v)) (cov_deriv (2*v)) he.1 he.2 K hk
  have hl := volume_lower P (cov_convex (2*v)) (cov_deriv (2*v)) (legendre_value v) hs he.1
  have hu : (∑ t, (obj (cov (2*v)) (beta P t) (pull P K t) - vol (F v) (beta P t))) ≤
      ∑ t, B * ‖square P t‖ * D (square P t) :=
    Finset.sum_le_sum (fun t _ => (h t).2.2)
  have hg' : |∑ t, (vol (F v) (beta P t) - (∑ i, regular (F v) (beta P t i))/6 -
      D (square P t)/64)| ≤ ∑ t, B * ‖square P t‖ * D (square P t) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun t _ => (h t).2.1))
  simp only [Finset.sum_sub_distrib,obj_total,mul_assoc,← Finset.mul_sum] at hu
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← avgReg_eq,← Finset.sum_div] at hg'
  simp only [mul_assoc,← Finset.mul_sum] at hg'
  have hu' := abs_le.mp hg'
  rw [mem_Icc,abs_le]
  constructor <;> constructor <;> linarith only [hm,hl,hu,hu']

theorem variance_sign :
    ∃ M : ℝ, 0 < M ∧
      ∀ {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)],
      FaceConnected P → (∀ e, M ≤ (degree P e : ℝ)) → ∀ L, Equations P L → ∀ v : ℝ,
      avgReg P (F v) ≤ energy P (cov (2*v)) L / 2 ∧
      (energy P (cov (2*v)) L / 2 = avgReg P (F v) ↔ ∀ e k, degree P e = degree P k) := by
  obtain ⟨M,C,hM,hC,h⟩ := variance_bound
  let r := √(1/(128*C))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨max M (2*π/r),by positivity,?_⟩
  intro T inst P inst' conn hd L he v
  have hh := (h P (fun e => (max_le_iff.mp (hd e)).1) L he v).2
  have hu : C * (∑ t, ‖square P t‖ * D (square P t)) ≤ (∑ t, D (square P t))/128 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun t _ => ?_
    have hb := beta_small P hr (fun e => (max_le_iff.mp (hd e)).2) t
    have hs : ‖square P t‖ ≤ 1/(128*C) := by
      rw [show square P t = Hessian.Y (beta P t) from rfl, y_norm]
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt (by positivity))
    have hj := mul_le_mul_of_nonneg_right hs (D_nonneg (square P t))
    exact (mul_le_mul_of_nonneg_left hj hC.le).trans_eq (by field_simp)
  have hlo := Finset.sum_nonneg (s := Finset.univ) (fun t _ => D_nonneg (square P t))
  have hle := abs_le.mp (hh.trans hu)
  rw [← D_zero_global P conn]
  exact ⟨by linarith only [hle,hlo],fun h => by linarith only [h,hle,hlo],
    fun h => by linarith only [h,hle]⟩

end CFMPA.Variance
