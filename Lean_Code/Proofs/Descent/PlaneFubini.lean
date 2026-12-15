import Lean_Code.Proofs.Descent.PlaneSection

/-! Slicing of the face integral and invariance under exchange of
the two possible edge parameters. -/
noncomputable section
namespace CFMPA.Density.Flux.Planar
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

variable (A : Realization.Gram) (a : Wall) (i : Fin 3)
    (hi : grad (normal A a) i ≠ 0) (k : Fin 2)
local notation "B" => normal A a

theorem by_axes {d : Slice → ℝ} (hd : Integrable d) :
    (∫ p, d p) = ∫ r : ℝ, ∫ z : ℝ, d (axis k r z) := by
  rw [by_pairs k hd]
  exact ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp'
    (fun u : Last => ∫ z : ℝ, d (pair k u z))).symm

theorem by_sections {d : Slice → ℝ} (hd : ContinuousOn d (face A B i)) :
    (∫ p in face A B i, d p) = ∫ r : ℝ, ∫ z in sectionSet A a i k r, d (axis k r z) := by
  have hs : MeasurableSet (face A B i) := (compact_graph A B i).measurableSet
  rw [← integral_indicator hs,by_axes k ((integrable_indicator_iff hs).mpr
    (hd.integrableOn_compact (compact_graph A B i)))]
  apply integral_congr_ae
  filter_upwards with r
  have h : MeasurableSet (sectionSet A a i k r) :=
    hs.preimage (axis_cont k continuous_const continuous_id).measurable
  rw [← integral_indicator h]
  rfl

theorem edge_cont (b d : Vec) : Continuous (edgeGraph b i d k) :=
  axis_cont k continuous_id (by unfold edgeHeight; fun_prop)

theorem compact (b d : Vec) : IsCompact (edgeGraph b i d k ⁻¹' face A b i) := by
  apply IsCompact.of_isClosed_subset ((compact_graph A b i).image
    (continuous_apply (k.succAbove 0)))
    ((compact_graph A b i).isClosed.preimage (edge_cont i k b d))
  intro r hr
  exact ⟨_,hr,axis_other k r _ _⟩

theorem on_edge {b : Vec} {f : Slice → ℝ} (hf : ContinuousOn f (face A b i)) (d : Vec) :
    IntegrableOn (fun r => f (edgeGraph b i d k r)) (edgeGraph b i d k ⁻¹' face A b i) :=
  (hf.comp (edge_cont i k b d).continuousOn (fun _ hx => hx)).integrableOn_compact
    (compact A i k b d)

theorem term_integrable {f : Slice → ℝ} (hf : ContinuousOn f (face A B i)) (w : Wall) :
    Integrable (fun r => term A a i k r f w) := by
  have h := (integrable_indicator_iff (compact A i k B (normal A w)).measurableSet).mpr
    (on_edge A i k hf (normal A w))
  exact h.const_mul _

theorem term_integral (f : Slice → ℝ) (w : Wall) :
    (∫ r, term A a i k r f w) =
      planeGrad B i (normal A w) k * edgeIntegral A B i (normal A w) k f := by
  let d := normal A w
  change (∫ r, (planeGrad B i d k / |planeGrad B i d k|) *
    (edgeGraph B i d k ⁻¹' face A B i).indicator (fun z => f (edgeGraph B i d k z)) r) =
      planeGrad B i d k * edgeIntegral A B i d k f
  rw [integral_const_mul,integral_indicator (compact A i k B d).measurableSet,edgeIntegral]
  ring

include hi in
theorem partial_integral {f d : Slice → ℝ} (hf : ContinuousOn f (face A B i))
    (hd : ContinuousOn d (face A B i))
    (der : ∀ r z, axis k r z ∈ face A B i →
      HasDerivAt (fun t => f (axis k r t)) (d (axis k r z)) z) :
    (∫ p in face A B i, d p) =
      ∑ w ∈ neighbors a, planeGrad B i (normal A w) k * edgeIntegral A B i (normal A w) k f := by
  rw [by_sections A a i k hd]
  trans (∫ r : ℝ, ∑ w ∈ neighbors a, term A a i k r f w)
  · apply integral_congr_ae
    filter_upwards [unique_edge A a i hi k] with r hr
    rw [line_ftc A a i hi k r hd (der r) hr]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    by_cases h : planeGrad B i (normal A w) k = 0
    · rw [term,h,zero_div,zero_mul]
    have no : edgeGraph B i (normal A w) k r ∉ face A B i :=
      fun hp => hw (neighbor_iff.mpr (active_neighbor A hi h hp))
    rw [term,Set.indicator_of_notMem no,mul_zero]
  rw [integral_finset_sum _ (f := fun w r => term A a i k r f w)
    (fun w _ => term_integrable A a i k hf w)]
  exact Finset.sum_congr rfl fun w _ => term_integral A a i k f w

theorem edge_eq {b d : Vec} {l : Fin 2} (hk : planeGrad b i d k ≠ 0)
    (hl : planeGrad b i d l ≠ 0) (f : Slice → ℝ) :
    edgeIntegral A b i d k f = edgeIntegral A b i d l f := by
  by_cases e : k = l
  · rw [e]
  have two : ∀ a b : Fin 2, a ≠ b → a.succAbove 0 = b := by decide
  have eq (r : ℝ) : edgeGraph b i d k r = edgeGraph b i d l
      (-(planeGrad b i d l / planeGrad b i d k) * r + edgeHeight b i d k 0) := by
    have H := edge_recover hl (edge_zero hk r)
    have he : edgeGraph b i d k r (l.succAbove 0) =
        -(planeGrad b i d l / planeGrad b i d k) * r + edgeHeight b i d k 0 := by
      rw [edgeGraph,two l k (Ne.symm e),axis_k,edgeHeight,edgeHeight,two k l e]
      ring
    rwa [he,eq_comm] at H
  rw [edgeIntegral,edgeIntegral,← integral_indicator (compact A i k b d).measurableSet,
    ← integral_indicator (compact A i l b d).measurableSet]
  let g (z : ℝ) := (face A b i).indicator f (edgeGraph b i d l z)
  change (∫ r, (face A b i).indicator f (edgeGraph b i d k r)) / |planeGrad b i d k| =
    (∫ r, g r) / |planeGrad b i d l|
  simp_rw [eq]
  rw [affine_integral g _ _ (neg_ne_zero.mpr (div_ne_zero hl hk)),abs_neg,abs_div]
  field_simp

end CFMPA.Density.Flux.Planar
