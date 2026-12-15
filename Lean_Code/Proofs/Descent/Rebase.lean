import Lean_Code.Proofs.Descent.Fubini

/-! Independence of the eliminated coordinate for dδ(b·x).
Hold the third coordinate fixed and change variables affinely in the
remaining coordinate. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

abbrev Last := Fin 1 → ℝ
def pair (k : Fin 2) (r : Last) (z : ℝ) : Slice :=
  k.insertNth (α := fun _ => ℝ) z r

@[simp] theorem pair_k (k : Fin 2) (r : Last) (z : ℝ) : pair k r z k = z :=
  Fin.insertNth_apply_same k _ _

@[simp] theorem pair_other (k : Fin 2) (r : Last) (z : ℝ) (s : Fin 1) :
    pair k r z (k.succAbove s) = r s := Fin.insertNth_apply_succAbove k _ _ _

theorem by_pairs (k : Fin 2) {g : Slice → ℝ} (hg : Integrable g) :
    (∫ y, g y) = ∫ r : Last, ∫ z : ℝ, g (pair k r z) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) k).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) k).symm
  exact (he.integral_comp' g).symm.trans
    (integral_prod_symm (g ∘ e) (he.integrable_comp_of_integrable hg))

theorem affine_integral (g : ℝ → ℝ) (a c : ℝ) (ha : a ≠ 0) :
    (∫ x, g (a * x + c)) = (∫ x, g x) / |a| := by
  let f (z : ℝ) := g (z + c)
  have hc : MeasurePreserving (MeasurableEquiv.addRight c) :=
    measurePreserving_add_right _ c
  have eh : (∫ z, f z) = ∫ z, g z := hc.integral_comp' g
  calc
    _ = ∫ y, f y ∂Measure.map (fun x : ℝ => a • x) MeasureTheory.volume :=
      (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 ha).unit).toMeasurableEquiv f).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul _ ha,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
        Module.finrank_self,pow_one,abs_inv,smul_eq_mul,eh,div_eq_mul_inv,mul_comm]

variable {b : Vec} {i j : Fin 3} {k l : Fin 2}

theorem height_pair (h : i.succAbove k = j) (r : Last) (z : ℝ) :
    height b i (pair k r z) = -(grad b j / grad b i) * z + height b i (pair k r 0) := by
  unfold height
  rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove (fun a =>
    grad b (i.succAbove a) * pair k r 0 a) k]
  simp only [pair_k,pair_other,h]
  ring

theorem switch (hi : grad b i ≠ 0) (hj : grad b j ≠ 0)
    (h : i.succAbove k = j) (h' : j.succAbove l = i) (r : Last) (z : ℝ) :
    graph b i (pair k r z) = graph b j (pair l r
      (-(grad b j / grad b i) * z + height b i (pair k r 0))) := by
  rw [← height_pair h]
  let p := graph b i (pair k r z)
  have hdrop : drop j p = pair l r (height b i (pair k r z)) := by
    ext a
    refine l.succAboveCases ?_ (fun s => ?_) a
    · simp only [drop,Fin.removeNth_apply,h',p,graph,line_i,pair_k]
    · have eq : ∀ (i j : Fin 3) (k l : Fin 2), i.succAbove k = j → j.succAbove l = i →
          ∀ s : Fin 1, j.succAbove (l.succAbove s) = i.succAbove (k.succAbove s) := by decide
      simp only [drop,Fin.removeNth_apply,eq i j k l h h',p,graph,line_other,pair_other]
  rw [← hdrop]
  exact (graph_drop hj (level_graph hi _)).symm

theorem change_pair (hi : grad b i ≠ 0) (hj : grad b j ≠ 0)
    (h : i.succAbove k = j) (h' : j.succAbove l = i) (r : Last) (f : Param → ℝ) :
    (∫ z, f (graph b i (pair k r z))) / |grad b i| =
    (∫ z, f (graph b j (pair l r z))) / |grad b j| := by
  let g (z : ℝ) := f (graph b j (pair l r z))
  simp_rw [switch hi hj h h' r]
  rw [affine_integral g _ _ (neg_ne_zero.mpr (div_ne_zero hj hi)),abs_neg,abs_div]
  dsimp only [g]
  field_simp

theorem integral_eq (A : Realization.Gram) {f : Param → ℝ} (hf : ContinuousOn f (region A))
    (hi : grad b i ≠ 0) (hj : grad b j ≠ 0) :
    integral A b i f = integral A b j f := by
  by_cases e : i = j
  · rw [e]
  obtain ⟨k,h⟩ := Fin.exists_succAbove_eq (Ne.symm e)
  obtain ⟨l,h'⟩ := Fin.exists_succAbove_eq e
  have integ (a : Fin 3) : Integrable (fun y => (region A).indicator f (graph b a y)) :=
    (integrable_indicator_iff (compact_graph A b a).measurableSet).mpr (on_graph A a hf b)
  rw [integral,integral,← integral_indicator (compact_graph A b i).measurableSet,
    ← integral_indicator (compact_graph A b j).measurableSet]
  change (∫ y, (region A).indicator f (graph b i y)) / |grad b i| =
    (∫ y, (region A).indicator f (graph b j y)) / |grad b j|
  rw [by_pairs k (integ i),by_pairs l (integ j),← integral_div,← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun r =>
    change_pair hi hj h h' r ((region A).indicator f))

end CFMPA.Density.Flux
