import Lean_Code.Proofs.Descent.PlaneFubini
import Lean_Code.Proofs.Volume.Pivot

/-! Divergence theorem in the actual chart of a lateral hexagon or a cut
triangle. Nonincident planes make no contribution. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

variable (A : Realization.Gram)

theorem axis_shift (k : Fin 2) (r u z : ℝ) :
    axis k r u + (z-u) • (Pi.single k 1 : Slice) = axis k r z := by
  ext j
  refine k.succAboveCases ?_ (fun _ => ?_) j <;> simp

theorem plane_combine (b : Vec) (i : Fin 3) (d : Vec) (l : Fin 2)
    (hl : planeGrad b i d l ≠ 0) {f : Slice → Slice} (hf : ContinuousOn f (face A b i)) :
    (∑ k, planeGrad b i d k * edgeIntegral A b i d k (fun p => f p k)) =
    edgeIntegral A b i d l (fun p => ∑ k, planeGrad b i d k * f p k) := by
  have hc (k : Fin 2) : ContinuousOn (fun p => f p k) (face A b i) :=
    (continuous_apply k).comp_continuousOn hf
  trans ∑ k, planeGrad b i d k * edgeIntegral A b i d l (fun p => f p k)
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hk : planeGrad b i d k = 0
    · rw [hk,zero_mul,zero_mul]
    rw [Planar.edge_eq A i k hk hl]
  unfold edgeIntegral
  rw [integral_finset_sum _ (f := fun k r => planeGrad b i d k * f (edgeGraph b i d l r) k)
    (fun k _ => (Planar.on_edge A i l (hc k) d).const_mul _), Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul,mul_div_assoc]

variable (w : Wall) (i : Fin 3)
local notation "B" => normal A w

theorem plane_divergence (hi : grad B i ≠ 0)
    {f D : Slice → Slice} (hf : ContinuousOn f (face A B i))
    (hD : ContinuousOn D (face A B i))
    (der : ∀ p ∈ face A B i, ∀ k, HasDerivAt
      (fun z : ℝ => f (p + z • (Pi.single k 1 : Slice)) k) (D p k) 0) :
    (∫ p in face A B i, ∑ k, D p k) =
      ∑ v ∈ neighbors w, edgeIntegral A B i (normal A v) (edgePivot B i (normal A v))
        (fun p => ∑ k, planeGrad B i (normal A v) k * f p k) := by
  have hc (k : Fin 2) : ContinuousOn (fun p => D p k) (face A B i) :=
    (continuous_apply k).comp_continuousOn hD
  have hK : IsCompact (face A B i) := compact_graph A B i
  rw [integral_finset_sum _ (f := fun k p => D p k)
    (fun k _ => (hc k).integrableOn_compact hK)]
  trans ∑ k, ∑ v ∈ neighbors w,
    planeGrad B i (normal A v) k * edgeIntegral A B i (normal A v) k (fun p => f p k)
  · apply Finset.sum_congr rfl
    intro k _
    apply Planar.partial_integral A w i hi k ((continuous_apply k).comp_continuousOn hf) (hc k)
    intro r z hz
    have H := der _ hz k
    rw [← sub_self z] at H
    simpa only [axis_shift,Function.comp_apply] using H.comp_sub_const z z
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v hv => plane_combine A B i _ _ (edgePivot_ne hi hv) hf

end CFMPA.Density.Flux
