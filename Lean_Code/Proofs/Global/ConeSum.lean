import Lean_Code.Proofs.Global.ConeCircle

/-! R2 Lemma 7.2. The angle sum in a tangent-plane decomposition.
The sum counts actual occurrences even in a quotient triangulation. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set MeasureTheory Sector
open scoped Classical
local instance period : Fact (0 < 2*π) := ⟨by positivity⟩

private theorem represents (θ : S) : ∃ x : XY, x ≠ 0 ∧ (direction x : S) = θ := by
  let a : Angle := θ
  exact ⟨ray a.toReal, ray_ne _, (ray_direction _).trans (Angle.coe_toReal _)⟩

theorem cone_sum {ι : Type} [Fintype ι] (u v : ι → XY) (α : ι → ℝ)
    (ha : ∀ i, α i ∈ Set.Ioo 0 Real.pi) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hang : ∀ i, (α i : Real.Angle) = direction (v i) - direction (u i))
    (cov : ∀ x : XY, x ≠ 0 → ∃ i, 0 ≤ det (u i) x ∧ 0 ≤ det x (v i))
    (sep : ∀ x : XY, ∀ i j, 0 < det (u i) x → 0 < det x (v i) →
      0 < det (u j) x → 0 < det x (v j) → i = j) : ∑ i, α i = 2*Real.pi := by
  let B (i : ι) := Metric.ball (center (u i) (α i)) (α i/2)
  let C (i : ι) := Metric.closedBall (center (u i) (α i)) (α i/2)
  have disj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro θ hi hj
    obtain ⟨x,hx,rfl⟩ := represents θ
    have H := opened (hu i) (hv i) (ha i) (hang i) hx hi
    have J := opened (hu j) (hv j) (ha j) (hang j) hx hj
    exact ne (sep x i j H.1 H.2 J.1 J.2)
  have all : Set.univ ⊆ ⋃ i, C i := by
    intro θ _
    obtain ⟨x,hx,rfl⟩ := represents θ
    obtain ⟨i,hl,hr⟩ := cov x hx
    exact Set.mem_iUnion.mpr ⟨i, closed (hu i) (hv i) (ha i) (hang i) hx hl hr⟩
  have hr (i : ι) : 2*(α i/2) ≤ 2*π := by linarith [(ha i).2,Real.pi_pos]
  have half (i : ι) : 2*(α i/2) = α i := by ring
  have hp : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ α i := fun i _ => (ha i).1.le
  apply (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg hp) (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg hp,← AddCircle.measure_univ (2*π)]
  apply le_antisymm
  · have hB (i) : volume (B i) = ENNReal.ofReal (α i) := by
      unfold B
      rw [ball_volume _ _ (hr i),half]
    simp_rw [← hB]
    rw [← measure_biUnion_finset disj (fun _ _ => measurableSet_ball)]
    exact measure_mono (subset_univ _)
  · have hC (i) : volume (C i) = ENNReal.ofReal (α i) := by
      unfold C
      rw [AddCircle.volume_closedBall,min_eq_right (hr i),half]
    refine (measure_mono all).trans ((measure_iUnion_le C).trans ?_)
    rw [tsum_fintype]
    simp [hC]
   
theorem cone_sum_pos {ι : Type} [Fintype ι] (u v : ι → XY) (α : ι → ℝ)
    (ha : ∀ i, α i ∈ Set.Ioo 0 Real.pi) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hang : ∀ i, (α i : Real.Angle) = direction (v i) - direction (u i))
    (cov : ∀ x : XY, x ≠ 0 → ∃ i, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • u i + t • v i)
    (sep : ∀ x : XY, ∀ i j, (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • u i + t • v i) →
      (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • u j + t • v j) → i = j) :
    ∑ i, α i = 2*Real.pi := by
  have h (i) := det_pos_of_angle (hu i) (hv i) (ha i) (hang i)
  apply cone_sum u v α ha hu hv hang
  · intro x hx
    obtain ⟨i,s,t,hs,ht,rfl⟩ := cov x hx
    have A : det (u i) (s • u i + t • v i) = t * det (u i) (v i) := by
      simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
    have B : det (s • u i + t • v i) (v i) = s * det (u i) (v i) := by
      simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
    exact ⟨i,(mul_nonneg ht (h i).le).trans A.ge,(mul_nonneg hs (h i).le).trans B.ge⟩
  · intro x i j hu hv hu' hv'
    exact sep x i j ⟨_,_,div_pos hv (h i),div_pos hu (h i),cone_coords (h i) x⟩
      ⟨_,_,div_pos hv' (h j),div_pos hu' (h j),cone_coords (h j) x⟩

end CFMPA.Dir
