import Lean_Code.Proofs.Descent.Section

/-! Fubini, the fundamental theorem of calculus and the eight faces. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

variable (A : Realization.Gram) (i : Fin 3)

theorem by_lines {d : Param → ℝ} (hd : Integrable d) :
    (∫ p, d p) = ∫ y : Slice, ∫ z : ℝ, d (line i y z) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  exact (he.integral_comp' d).symm.trans
    (integral_prod_symm (d ∘ e) (he.integrable_comp_of_integrable hd))

theorem by_sections {d : Param → ℝ} (hd : ContinuousOn d (region A)) :
    (∫ p in region A, d p) = ∫ y : Slice, ∫ z in sectionSet A i y, d (line i y z) := by
  have hs := (region_compact A).measurableSet
  rw [← integral_indicator hs,by_lines i ((integrable_indicator_iff hs).mpr
    (hd.integrableOn_compact (region_compact A)))]
  apply integral_congr_ae
  filter_upwards with y
  have h : MeasurableSet (sectionSet A i y) :=
    hs.preimage (line_cont i continuous_const continuous_id).measurable
  rw [← integral_indicator h]
  rfl

theorem on_graph {f : Param → ℝ} (hf : ContinuousOn f (region A)) (b : Vec) :
    IntegrableOn (fun y => f (graph b i y)) (graph b i ⁻¹' region A) :=
  (hf.comp (graph_cont b i).continuousOn (fun _ hx => hx)).integrableOn_compact
    (compact_graph A b i)

theorem term_integrable {f : Param → ℝ} (hf : ContinuousOn f (region A)) (w : Wall) :
    Integrable (fun y => term A i y f w) := by
  have h := (integrable_indicator_iff (compact_graph A (normal A w) i).measurableSet).mpr
    (on_graph A i hf (normal A w))
  exact h.const_mul _

theorem term_integral (f : Param → ℝ) (w : Wall) :
    (∫ y, term A i y f w) = grad (normal A w) i * integral A (normal A w) i f := by
  let b := normal A w
  change (∫ y, (grad b i / |grad b i|) *
    (graph b i ⁻¹' region A).indicator (fun u => f (graph b i u)) y) =
      grad b i * integral A b i f
  rw [integral_const_mul,integral_indicator (compact_graph A b i).measurableSet,integral]
  ring

theorem partial_integral {f d : Param → ℝ} (hf : ContinuousOn f (region A))
    (hd : ContinuousOn d (region A))
    (der : ∀ y z, line i y z ∈ region A →
      HasDerivAt (fun t => f (line i y t)) (d (line i y z)) z) :
    (∫ p in region A, d p) = ∑ w, grad (normal A w) i * integral A (normal A w) i f := by
  rw [by_sections A i hd]
  trans (∫ y : Slice, ∑ w, term A i y f w)
  · apply integral_congr_ae
    filter_upwards [unique_hit A i] with y hy
    exact line_ftc A i y hd (der y) hy
  rw [integral_finset_sum _ (f := fun w y => term A i y f w)
    (fun w _ => term_integrable A i hf w)]
  exact Finset.sum_congr rfl fun w _ => term_integral A i f w

end CFMPA.Density.Flux
