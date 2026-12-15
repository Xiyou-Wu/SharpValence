import Lean_Code.Proofs.Hessian.Jacobian

/-! No interior critical points, by differentiation of the recovered cosh coordinates. -/
noncomputable section
namespace CFMPA.Hessian
open CFMP7 CFMP7.Cell CFMPA.Global Real Set Filter Topology

theorem jacobian_cont : ContinuousOn (fderiv ℝ angle) domain :=
  fun L h => ((smooth L h.2).continuousAt_fderiv (by norm_num)).continuousWithinAt

private theorem lin_sum (J : Six →L[ℝ] Six) (v : Six) (i : Fin 6) :
    J v i = ∑ j, v j * J (Pi.single j 1) i := by
  have he : v = ∑ j, v j • (Pi.single j 1 : Six) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = J (∑ j, v j • (Pi.single j 1 : Six)) i := congrArg (fun w => J w i) he
    _ = _ := by simp [map_sum, Finset.sum_apply]

theorem jacobian_symm (L : Six) (h : L ∈ domain) (v w : Six) :
    (∑ i, v i * fderiv ℝ angle L w i) = ∑ i, w i * fderiv ℝ angle L v i := by
  simp only [lin_sum _ w, lin_sum _ v, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [block_symm_entry L h.2 h.1 j i]
  ring

theorem line_deriv (L v : Six) :
    HasDerivAt (fun t : ℝ => L + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add L)

theorem jacobian_inj_of_recovery (R : Six → Six)
    (hr : ∀ L ∈ domain, ∀ i, R (angle L) i = cosh (L i))
    (hd : ∀ L ∈ domain, DifferentiableAt ℝ R (angle L))
    (L : Six) (h : L ∈ domain) : Function.Injective (fderiv ℝ angle L) := by
  have hh := (hd L h).hasFDerivAt.comp L (block_diff L h.2).hasFDerivAt
  have ident (v : Six) (i : Fin 6) :
      fderiv ℝ R (angle L) (fderiv ℝ angle L v) i = sinh (L i) * v i := by
    have hg := hasDerivAt_pi.mp
      (hh.comp_hasDerivAt_of_eq 0 (line_deriv L v) (by simp)) i
    have hc : HasDerivAt (fun t : ℝ => cosh ((L + t • v) i)) (sinh (L i) * v i) 0 := by
      simpa using (Gram.cosh_deriv ((L + (0 : ℝ) • v) i)).comp 0
        (hasDerivAt_pi.mp (line_deriv L v) i)
    apply hg.unique
    apply hc.congr_of_eventuallyEq
    have ht : ∀ᶠ t : ℝ in 𝓝 0, L + t • v ∈ domain :=
      (line_deriv L v).continuousAt.eventually (open_domain.eventually_mem (by simpa using h))
    filter_upwards [ht] with t ht
    exact hr _ ht i
  intro v w he
  funext i
  apply mul_left_cancel₀ (sh_pos (h.1 i)).ne'
  rw [← ident v i, ← ident w i, he]

end CFMPA.Hessian
