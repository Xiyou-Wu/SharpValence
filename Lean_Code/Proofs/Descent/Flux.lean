import Lean_Code.Proofs.Global.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Face charts for the divergence theorem in the affine barycentric slice.
Each of the eight supporting planes is a homogeneous linear covector. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory
open scoped Classical

abbrev Slice := Fin 2 → ℝ
abbrev Wall := Idx ⊕ Idx

def normal (A : Realization.Gram) : Wall → Vec
  | .inl k => -Pi.single k 1
  | .inr k => A.g k

def grad (b : Vec) : Param := fun i => b i.succ - b 0

def level (b : Vec) (p : Param) := ∑ k, point p k * b k

def line (i : Fin 3) (y : Slice) (z : ℝ) : Param :=
  i.insertNth (α := fun _ => ℝ) z y

def drop (i : Fin 3) (p : Param) : Slice := i.removeNth p

def height (b : Vec) (i : Fin 3) (y : Slice) :=
  -(b 0 + ∑ j : Fin 2, grad b (i.succAbove j) * y j) / grad b i

def graph (b : Vec) (i : Fin 3) (y : Slice) : Param := line i y (height b i y)

def integral (A : Realization.Gram) (b : Vec) (i : Fin 3) (f : Param → ℝ) :=
  (∫ y in graph b i ⁻¹' region A, f (graph b i y)) / |grad b i|

@[simp] theorem level_side (A : Realization.Gram) (k : Idx) (p : Param) :
    level (normal A (.inl k)) p = -point p k := by
  simp [level,normal,Pi.single_apply]

@[simp] theorem level_cut (A : Realization.Gram) (k : Idx) (p : Param) :
    level (normal A (.inr k)) p = row A (point p) k := rfl

theorem mem_iff (A : Realization.Gram) (p : Param) :
    p ∈ region A ↔ ∀ w, level (normal A w) p ≤ 0 := by
  constructor
  · intro h w
    cases w with
    | inl k => simpa using h.nonneg k
    | inr k => exact h.cut k
  · intro h
    exact ⟨fun k => by simpa using h (.inl k),point_total p,fun k => h (.inr k)⟩

theorem level_eq (b : Vec) (p : Param) :
    level b p = b 0 + ∑ i, grad b i * p i := by
  simp [level,point,grad,Fin.sum_univ_succ]
  ring

@[simp] theorem line_i (i : Fin 3) (y : Slice) (z : ℝ) : line i y z i = z :=
  Fin.insertNth_apply_same i _ _

@[simp] theorem line_other (i : Fin 3) (y : Slice) (z : ℝ) (j : Fin 2) :
    line i y z (i.succAbove j) = y j := Fin.insertNth_apply_succAbove i _ _ _

@[simp] theorem drop_line (i : Fin 3) (y : Slice) (z : ℝ) : drop i (line i y z) = y :=
  Fin.removeNth_insertNth i _ _

@[simp] theorem line_drop (i : Fin 3) (p : Param) : line i (drop i p) (p i) = p :=
  Fin.insertNth_self_removeNth i p

@[simp] theorem drop_graph (b : Vec) (i : Fin 3) (y : Slice) : drop i (graph b i y) = y :=
  drop_line i y _

theorem level_line (b : Vec) (i : Fin 3) (y : Slice) (z : ℝ) :
    level b (line i y z) =
      grad b i * z + (b 0 + ∑ j : Fin 2, grad b (i.succAbove j) * y j) := by
  rw [level_eq,Fin.sum_univ_succAbove _ i]
  simp only [line_i,line_other]
  ring

theorem level_graph {b : Vec} {i : Fin 3} (h : grad b i ≠ 0) (y : Slice) :
    level b (graph b i y) = 0 := by
  rw [graph,level_line,height,mul_div_cancel₀ _ h,neg_add_cancel]

theorem graph_eq {b : Vec} {i : Fin 3} (h : grad b i ≠ 0) {y : Slice} {z : ℝ}
    (hz : level b (line i y z) = 0) : graph b i y = line i y z := by
  rw [graph]
  congr 1
  rw [height,div_eq_iff h]
  rw [level_line] at hz
  linarith

theorem graph_drop {b : Vec} {i : Fin 3} (h : grad b i ≠ 0) {p : Param}
    (hp : level b p = 0) : graph b i (drop i p) = p :=
  (graph_eq h (z := p i) (by rwa [line_drop])).trans (line_drop i p)

theorem level_cont (b : Vec) : Continuous (level b) :=
  continuous_finset_sum _ (fun k _ => ((continuous_apply k).comp point_cont).mul continuous_const)

theorem line_cont {E : Type} [TopologicalSpace E] {y : E → Slice} {z : E → ℝ}
    (i : Fin 3) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t => line i (y t) (z t)) := by
  apply continuous_pi
  intro k
  refine i.succAboveCases ?_ (fun j => ?_) k
  · simpa only [line_i] using hz
  · simp only [line_other]
    exact (continuous_apply j).comp hy

theorem drop_cont (i : Fin 3) : Continuous (drop i) :=
  continuous_pi fun j => continuous_apply (i.succAbove j)

theorem graph_cont (b : Vec) (i : Fin 3) : Continuous (graph b i) :=
  line_cont i continuous_id (by unfold height; fun_prop)

theorem compact_graph (A : Realization.Gram) (b : Vec) (i : Fin 3) :
    IsCompact (graph b i ⁻¹' region A) := by
  apply IsCompact.of_isClosed_subset ((region_compact A).image (drop_cont i))
    ((region_compact A).isClosed.preimage (graph_cont b i))
  intro y hy
  exact ⟨_,hy,drop_graph b i y⟩

theorem line_derivative (i : Fin 3) (y : Slice) (z : ℝ) :
    HasDerivAt (line i y) (Pi.single i (1:ℝ)) z := by
  apply hasDerivAt_pi.mpr
  intro k
  refine i.succAboveCases ?_ (fun j => ?_) k
  · simpa only [line_i,Pi.single_eq_same] using hasDerivAt_id' z
  · simp only [line_other,Pi.single_eq_of_ne (i.succAbove_ne j)]
    exact hasDerivAt_const _ _

end CFMPA.Density.Flux
