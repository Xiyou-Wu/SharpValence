import Lean_Code.Proofs.Descent.Rebase
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Divergence theorem on the actual affine barycentric truncated
tetrahedron. The face measure is the homogeneous delta measure. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

variable (A : Realization.Gram)

def coordinate (k : Idx) : Fin 3 := Fin.cases 0 (fun j => j) k

def pivot : Wall → Fin 3 := Sum.elim coordinate coordinate

theorem pivot_ok (w : Wall) : grad (normal A w) (pivot w) ≠ 0 := by
  rcases w with k|k <;> induction k using Fin.cases with
  | zero =>
    simp [pivot,coordinate,grad,normal]
    all_goals linarith [A.diag 0,A.off 0 1 (by decide)]
  | succ j =>
    simp [pivot,coordinate,grad,normal,A.diag]
    all_goals linarith [A.off j.succ 0 (Fin.succ_ne_zero j)]

theorem line_shift (i : Fin 3) (y : Slice) (u z : ℝ) :
    line i y u + (z-u) • (Pi.single i 1 : Param) = line i y z := by
  ext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp
  · simp

theorem combine (b : Vec) (j : Fin 3) (hj : grad b j ≠ 0) {f : Param → Param} (hf : ContinuousOn f (region A)) :
    (∑ i, grad b i * integral A b i (fun p => f p i)) =
    integral A b j (fun p => ∑ i, grad b i * f p i) := by
  have hc (i : Fin 3) : ContinuousOn (fun p => f p i) (region A) :=
    (continuous_apply i).comp_continuousOn hf
  trans ∑ i, grad b i * integral A b j (fun p => f p i)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : grad b i = 0
    · rw [hi,zero_mul,zero_mul]
    rw [integral_eq A (hc i) hi hj]
  unfold integral
  rw [integral_finset_sum _ (f := fun i y => grad b i * f (graph b j y) i)
    (fun i _ => (on_graph A j (hc i) b).const_mul _), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,mul_div_assoc]

theorem divergence (k : Wall → Fin 3) (hk : ∀ w, grad (normal A w) (k w) ≠ 0)
    {f D : Param → Param} (hf : ContinuousOn f (region A)) (hD : ContinuousOn D (region A))
    (der : ∀ p ∈ region A, ∀ i, HasDerivAt
      (fun z : ℝ => f (p + z • (Pi.single i 1 : Param)) i) (D p i) 0) :
    (∫ p in region A, ∑ i, D p i) =
      ∑ w, integral A (normal A w) (k w) (fun p => ∑ i, grad (normal A w) i * f p i) := by
  have hc (i : Fin 3) : ContinuousOn (fun p => D p i) (region A) :=
    (continuous_apply i).comp_continuousOn hD
  rw [integral_finset_sum _ (f := fun i p => D p i)
    (fun i _ => (hc i).integrableOn_compact (region_compact A))]
  trans ∑ i, ∑ w, grad (normal A w) i * integral A (normal A w) i (fun p => f p i)
  · apply Finset.sum_congr rfl
    intro i _
    apply partial_integral A i ((continuous_apply i).comp_continuousOn hf) (hc i)
    intro y z hz
    have H := der _ hz i
    rw [← sub_self z] at H
    simpa only [line_shift,Function.comp_apply] using H.comp_sub_const z z
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => combine A _ _ (hk w) hf

end CFMPA.Density.Flux
