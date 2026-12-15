import Lean_Code.Proofs.Volume.Lateral

/-! Pair the oriented facets in the boundary-of-boundary computation.
Only the six complementary slots of two lateral walls survive. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMPA.Hessian
open scoped Classical

set_option maxHeartbeats 600000 in
theorem wallSum (F : Wall → Wall → ℝ) (g : Fin 6 → ℝ)
    (hs : ∀ i j : Idx, i ≠ j →
      F (.inl i) (.inl j) + F (.inl j) (.inl i) = g (oppSlot i j))
    (hc : ∀ i j : Idx, i ≠ j →
      F (.inl i) (.inr j) + F (.inr j) (.inl i) = 0) :
    (∑ w, ∑ t ∈ neighbors w, F w t) = ∑ k, g k := by
  have h4 (f : Idx → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
    simp [Fin.sum_univ_succ]
    ring!
  have h6 : ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
    simp [Fin.sum_univ_succ]
    ring!
  have hw (f : Wall → ℝ) : ∑ w, f w = (∑ i, f (.inl i)) + ∑ i, f (.inr i) :=
    Fintype.sum_sum_type f
  simp only [neighbors,Finset.sum_filter,hw,h4,h6]
  simp +decide only [adjacent,ite_true,ite_false]
  simp [zero_add, add_zero]
  linarith only [(show F (.inl 0) (.inl 1) + F (.inl 1) (.inl 0) = g 5 from hs 0 1 (by decide)),
    hc 0 1 (by decide),
    (show F (.inl 0) (.inl 2) + F (.inl 2) (.inl 0) = g 4 from hs 0 2 (by decide)),
    hc 0 2 (by decide),
    (show F (.inl 0) (.inl 3) + F (.inl 3) (.inl 0) = g 3 from hs 0 3 (by decide)),
    hc 0 3 (by decide),
    hc 1 0 (by decide),
    (show F (.inl 1) (.inl 2) + F (.inl 2) (.inl 1) = g 2 from hs 1 2 (by decide)),
    hc 1 2 (by decide),
    (show F (.inl 1) (.inl 3) + F (.inl 3) (.inl 1) = g 1 from hs 1 3 (by decide)),
    hc 1 3 (by decide),
    hc 2 0 (by decide),
    hc 2 1 (by decide),
    (show F (.inl 2) (.inl 3) + F (.inl 3) (.inl 2) = g 0 from hs 2 3 (by decide)),
    hc 2 3 (by decide),
    hc 3 0 (by decide),
    hc 3 1 (by decide),
    hc 3 2 (by decide)]

end CFMPA.Density.Flux
