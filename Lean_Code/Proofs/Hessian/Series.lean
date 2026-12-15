import Lean_Code.Proofs.Hessian.Cauchy

/-! R2 Proposition vol:all. Uniform convergence of the local power
series and of its Cauchy expansion at a sum of pairs of indices. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7.Cell

private theorem analytic_defect (i : Fin 6) :
    AnalyticAt ℝ (fun x => 1 - H i x) 0 :=
  analyticAt_const.sub (H_analytic i)

def ψ (i : Fin 6) : FormalMultilinearSeries ℝ Six ℝ := (analytic_defect i).choose

theorem ψ_at (i : Fin 6) : HasFPowerSeriesAt (fun x => 1 - H i x) (ψ i) 0 :=
  (analytic_defect i).choose_spec

@[simp] theorem ψ_zero (i : Fin 6) : ψ i 0 = 0 := by
  ext v
  simpa using (ψ_at i).coeff_zero v

private theorem growth (i : Fin 6) : ∃ d : ℝ, 0 < d ∧ ∀ j, ‖ψ i j‖ ≤ d^j := by
  obtain ⟨C,r,hC,hr,h⟩ := (ψ i).le_mul_pow_of_radius_pos (ψ_at i).radius_pos
  refine ⟨max C 1*r, by positivity, ?_⟩
  intro j
  by_cases hj : j = 0
  · subst j; rw [ψ_zero,norm_zero,pow_zero]; exact zero_le_one
  rw [mul_pow]
  exact (h j).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
    (le_self_pow₀ (le_max_right _ _) hj)) (by positivity))

theorem ψ_radius : ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ D*δ < 1 ∧
    (∀ i j, ‖ψ i j‖ ≤ D^j) ∧
    (∀ i (u : Six), ‖u‖ ≤ δ → HasSum (fun j => ψ i j (fun _ => u)) (1-H i u)) ∧
    (∀ i (u : ℕ × ℕ → Six), Summable (fun n => ‖u n‖) → (∑' n, ‖u n‖) ≤ δ →
      HasSum (fun p : Σ j:ℕ, Fin j → ℕ × ℕ => ψ i p.1 (fun t => u (p.2 t))) (1-H i (∑' n, u n)) ∧
      Summable (fun p : Σ j:ℕ, Fin j → ℕ × ℕ => ‖ψ i p.1 (fun t => u (p.2 t))‖)) := by
  choose d hd hb using growth
  let D := ∑ i, d i
  have he (i : Fin 6) : d i ≤ D := Finset.single_le_sum (f := d)
    (fun j _ => (hd j).le) (Finset.mem_univ _)
  have hp := (hd 0).trans_le (he 0)
  have hg (i : Fin 6) (j : ℕ) : ‖ψ i j‖ ≤ D^j :=
    (hb i j).trans (pow_le_pow_left₀ (hd i).le (he i) _)
  have ht := eventually_all.mpr fun i => (ψ_at i).eventually_hasSum
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  let δ := min r (1/(2*D))
  have hδ : 0 < δ := by unfold δ; positivity
  have hlt : D*δ < 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right r (1/(2*D))) hp.le).trans_lt ?_
    field_simp
    norm_num
  have hs (i : Fin 6) (u : Six) (hu : ‖u‖ ≤ δ) :
      HasSum (fun j => ψ i j (fun _ => u)) (1-H i u) := by
    have hh : u ∈ Metric.closedBall (0 : Six) r := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hu.trans (min_le_left _ _)
    simpa using h hh i
  refine ⟨D,δ,hp,hδ,hlt,hg,hs,?_⟩
  intro i u hu hub
  exact cauchy_sum hp hδ hlt (hg i) hu hub (hs i _ ((norm_tsum_le_tsum_norm hu).trans hub))

end CFMPA.Hessian
