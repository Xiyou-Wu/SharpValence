import Lean_Code.Proofs.Hessian.Inverse

/-! Expanding multilinear series on diagonal arguments which are sums.
The index type need not be countable. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7.Cell
variable {ι : Type} {j : ℕ}

private theorem finite_box :
    Tendsto (fun s : Finset ι => Fintype.piFinset (fun _ : Fin j => s)) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (t.biUnion fun r => Finset.univ.image r)] with s hs
  intro r hr
  apply Fintype.mem_piFinset.mpr
  intro i
  exact hs (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

theorem word_bound (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Six) ℝ)
    (u : ι → Six) (hu : Summable (fun n => ‖u n‖)) :
    Summable (fun p : Fin j → ι => ‖A (fun k => u (p k))‖) ∧
    (∑' p : Fin j → ι, ‖A (fun k => u (p k))‖) ≤ ‖A‖ * (∑' i, ‖u i‖)^j := by
  classical
  have hb (t : Finset (Fin j → ι)) : (∑ p ∈ t, ‖A (fun k => u (p k))‖) ≤
      ‖A‖ * (∑' i, ‖u i‖)^j := by
    obtain ⟨s,hs⟩ := (finite_box.eventually (eventually_ge_atTop t)).exists
    calc _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin j => s), ‖A (fun k => u (p k))‖ :=
           Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
         _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin j => s),
             ‖A‖ * ∏ k, ‖u (p k)‖ := Finset.sum_le_sum (fun p _ => A.le_opNorm _)
         _ = ‖A‖ * (∑ i ∈ s, ‖u i‖)^j := by
           rw [← Finset.mul_sum,Finset.sum_pow' s (fun i => ‖u i‖) j]
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
           (hu.sum_le_tsum s (fun _ _ => norm_nonneg _)) j) (norm_nonneg _)
  have he := summable_of_sum_le (fun p : Fin j → ι => norm_nonneg (A (fun k => u (p k)))) hb
  exact ⟨he, he.tsum_le_of_sum_le hb⟩

theorem word_sum (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Six) ℝ)
    (u : ι → Six) (hu : Summable (fun n => ‖u n‖)) :
    HasSum (fun p : Fin j → ι => A (fun k => u (p k))) (A (fun _ => ∑' i, u i)) := by
  have hs := (word_bound A u hu).1.of_norm
  have he : Tendsto (fun s : Finset ι => fun _ : Fin j => ∑ i ∈ s, u i) atTop
      (𝓝 fun _ => ∑' i, u i) := tendsto_pi_nhds.mpr fun _ => hu.of_norm.hasSum
  have ha := (map_continuous A).continuousAt.tendsto.comp he
  have hb := Tendsto.comp hs.hasSum (finite_box (ι := ι) (j := j))
  have eq := tendsto_nhds_unique hb (show Tendsto
    (fun s : Finset ι => ∑ p ∈ Fintype.piFinset (fun _ : Fin j => s), A (fun k => u (p k)))
    atTop (𝓝 (A (fun _ => ∑' i, u i))) from by
      convert ha using 1
      ext s
      exact (A.map_sum_finset (fun _ i => u i) (fun _ => s)).symm)
  exact eq ▸ hs.hasSum

theorem cauchy_sum {P : FormalMultilinearSeries ℝ Six ℝ} {D δ : ℝ} (hd : 0 < D)
    (hδ : 0 < δ) (hlt : D*δ < 1) (hP : ∀ j, ‖P j‖ ≤ D^j)
    {u : ι → Six} (hu : Summable (fun n => ‖u n‖)) (hub : (∑' n, ‖u n‖) ≤ δ)
    {b : ℝ} (hb : HasSum (fun j => P j (fun _ => ∑' n, u n)) b) :
    HasSum (fun p : Σ j:ℕ, Fin j → ι => P p.1 (fun t => u (p.2 t))) b ∧
    Summable (fun p : Σ j:ℕ, Fin j → ι => ‖P p.1 (fun t => u (p.2 t))‖) := by
  have ha : Summable (fun p : Σ j:ℕ, Fin j → ι => ‖P p.1 (fun t => u (p.2 t))‖) := by
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun j => (word_bound (P j) u hu).1, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (mul_pos hd hδ).le hlt)
    intro j
    rw [mul_pow]
    exact (word_bound (P j) u hu).2.trans
      (mul_le_mul (hP j) (pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _) hub j)
        (by positivity) (by positivity))
  exact ⟨hb.sigma_of_hasSum (fun j => word_sum (P j) u hu) ha.of_norm,ha⟩

end CFMPA.Hessian
