import Lean_Code.Proofs.Global.Moving
import Lean_Code.Proofs.Octahedron

/-! Any truncated hyperbolic simplex has volume strictly smaller than the
regular ideal octahedron. Singular Gram data contribute zero. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian CFMPA.Global Filter Topology MeasureTheory Real
open scoped Classical

theorem blockVolume_lt {x : Six} (hx : x ∈ domain) : blockVolume x < Oct.v8 := by
  rw [normalized_unique Oct.v8 blockVolume blockVolume_deriv Oct.regular_limit hx,dualValue]
  have pos : 0 < evalAngle x x :=
    Finset.sum_pos (fun i _ => mul_pos (hx.1 i) (hx.2 i).1) Finset.univ_nonempty
  have zero : evalAngle 0 x = 0 := by
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    simp only [angle,Pi.zero_apply,cosh_zero]
    exact Gram.angle_zero _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl
  have tend : Tendsto (fun t : ℝ => evalAngle (t • x) x) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero] using (((eval_cont x).comp (show Continuous (fun t : ℝ => t • x) by fun_prop)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,htx⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin) (tend.eventually (gt_mem_nhds pos))).exists
  have hp : 0 < t := ht
  have hlt : evalAngle (t • x) x < evalAngle x x := htx
  have hor : t • x ∈ orthant := fun i => (mul_pos hp (hx.1 i)).le
  have h1 := cov_support (2*Oct.v8) hor (show (0:Six) ∈ orthant from fun _ => le_rfl)
  have h2 := cov_support (2*Oct.v8) (show x ∈ orthant from fun i => (hx.1 i).le) hor
  rw [zero_sub,map_neg,map_smul,smul_eq_mul,cov_zero] at h1
  rw [map_sub,map_smul,smul_eq_mul] at h2
  simp only [angleForm_apply] at h1 h2
  unfold evalAngle at hlt ⊢
  linarith only [h1,h2,mul_lt_mul_of_pos_left hlt hp]

theorem oct_pos : 0 < Oct.v8 := by
  obtain ⟨_,h⟩ := regular_germ.exists
  exact (blockVolume_pos h).trans (blockVolume_lt h)

private theorem parametrize (A : Realization.Gram) :
    ∃ (x : Six) (hx : ∀ i, 0 < x i), shape x hx = A ∧ cosh ∘ x = Frame.slots A := by
  let X := Frame.slots A
  let x := fun i => Real.log (X i + Real.sqrt (X i ^ 2 - 1))
  have hx : ∀ i, 0 < x i := fun i =>
    Real.log_pos ((Frame.slots_pos A i).trans_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have he : cosh ∘ x = X := by
    funext i
    have hu : 1 < X i := Frame.slots_pos A i
    have h : (X i + √(X i ^ 2 - 1))⁻¹ = X i - √(X i ^ 2 - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_two_sub_pow_two, Real.sq_sqrt (sub_nonneg.mpr (one_le_pow₀ hu.le)), sub_sub_cancel]
    have hp : 0 < X i := zero_lt_one.trans hu
    simp only [Function.comp_apply,x,cosh_eq,Real.exp_neg,Real.exp_log (by positivity : 0 < X i + √(X i ^ 2 - 1)),h]
    ring
  refine ⟨x,hx,?_,he⟩
  have he' (i) : cosh (x i) = Frame.slots A i := congrFun he i
  suffices hh : (shape x hx).g = A.g by
    exact (show ∀ B C : Realization.Gram, B.g = C.g → B = C from by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl; rfl) _ _ hh
  funext i j
  by_cases h : i = j
  · subst j; rw [(shape x hx).diag,A.diag]
  change (if i = j then 1 else -cosh (x (Glue.index i j))) = _
  rw [if_neg h,he']
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact neg_neg _ | exact (neg_neg _).trans (A.symm _ _)

theorem volume_lt (A : Realization.Gram) : Density.volume A < Oct.v8 := by
  by_cases h : Ordinary A
  · obtain ⟨x,hx,rfl,he⟩ := parametrize A
    have hd : x ∈ domain := ⟨hx,fun i => (Local.angle_iff_disc hx i).mpr (by rw [he]; exact h)⟩
    simpa [blockVolume,hx] using blockVolume_lt hd
  have hn : Frame.Δ (Frame.slots A) ≤ 0 := not_lt.mp h
  simpa [Density.volume,density,sqrt_eq_zero_of_nonpos hn] using oct_pos

theorem volume_nonneg (A : Realization.Gram) : 0 ≤ Density.volume A :=
  setIntegral_nonneg (region_compact A).measurableSet fun _ _ =>
    div_nonneg (sqrt_nonneg _) (sq_nonneg _)

end CFMPA.Density
