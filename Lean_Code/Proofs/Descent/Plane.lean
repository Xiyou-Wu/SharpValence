import Lean_Code.Proofs.Descent.Divergence

/-! The induced coordinates and affine constraints on one chosen face.
The remaining one-dimensional parameter is a real coordinate. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

def face (A : Realization.Gram) (b : Vec) (i : Fin 3) : Set Slice := graph b i ⁻¹' region A

def planeGrad (b : Vec) (i : Fin 3) (d : Vec) (k : Fin 2) :=
  grad d (i.succAbove k) - grad d i / grad b i * grad b (i.succAbove k)

def edgePivot (b : Vec) (i : Fin 3) (d : Vec) : Fin 2 :=
  if planeGrad b i d 0 ≠ 0 then 0 else 1

def planeLevel (b : Vec) (i : Fin 3) (d : Vec) (y : Slice) := level d (graph b i y)

def axis (k : Fin 2) (r z : ℝ) : Slice := pair k (fun _ => r) z

def edgeHeight (b : Vec) (i : Fin 3) (d : Vec) (k : Fin 2) (r : ℝ) :=
  -(level d (graph b i 0) + planeGrad b i d (k.succAbove 0) * r) / planeGrad b i d k

def edgeGraph (b : Vec) (i : Fin 3) (d : Vec) (k : Fin 2) (r : ℝ) : Slice :=
  axis k r (edgeHeight b i d k r)

def edgeIntegral (A : Realization.Gram) (b : Vec) (i : Fin 3) (d : Vec) (k : Fin 2)
    (f : Slice → ℝ) :=
  (∫ r in edgeGraph b i d k ⁻¹' face A b i, f (edgeGraph b i d k r)) / |planeGrad b i d k|

def adjacent : Wall → Wall → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr b => a ≠ b
  | .inr a, .inl b => a ≠ b
  | .inr _, .inr _ => False

def neighbors (w : Wall) := Finset.univ.filter (adjacent w)

@[simp] theorem neighbor_iff {w v : Wall} : v ∈ neighbors w ↔ adjacent w v := by
  simp [neighbors]

@[simp] theorem axis_k (k : Fin 2) (r z : ℝ) : axis k r z k = z := pair_k _ _ _
@[simp] theorem axis_other (k : Fin 2) (r z : ℝ) (s : Fin 1) :
    axis k r z (k.succAbove s) = r := pair_other _ _ _ _

theorem planeLevel_eq (b : Vec) (i : Fin 3) (d : Vec) (y : Slice) :
    planeLevel b i d y = level d (graph b i 0) + ∑ k, planeGrad b i d k * y k := by
  simp only [planeLevel,graph,level_line,height,Fin.sum_univ_succ,Pi.zero_apply,
    planeGrad,Finset.univ_eq_empty,Finset.sum_empty]
  ring

theorem plane_axis (b : Vec) (i : Fin 3) (d : Vec) (k : Fin 2) (r z : ℝ) :
    planeLevel b i d (axis k r z) = planeGrad b i d k * z +
      (level d (graph b i 0) + planeGrad b i d (k.succAbove 0) * r) := by
  rw [planeLevel_eq,Fin.sum_univ_succAbove _ k]
  simp only [axis_k,axis_other,Fin.sum_univ_one]
  ring

theorem edge_zero {b d : Vec} {i : Fin 3} {k : Fin 2} (h : planeGrad b i d k ≠ 0) (r : ℝ) :
    planeLevel b i d (edgeGraph b i d k r) = 0 := by
  rw [edgeGraph,plane_axis,edgeHeight,mul_div_cancel₀ _ h,neg_add_cancel]

theorem edge_recover {b d : Vec} {i : Fin 3} {k : Fin 2} (h : planeGrad b i d k ≠ 0)
    {y : Slice} (hy : planeLevel b i d y = 0) :
    edgeGraph b i d k (y (k.succAbove 0)) = y := by
  have eq : axis k (y (k.succAbove 0)) (y k) = y := by
    ext j
    refine k.succAboveCases ?_ (fun t => ?_) j
    · exact axis_k _ _ _
    · rw [axis_other,Subsingleton.elim t 0]
  have H := plane_axis b i d k (y (k.succAbove 0)) (y k)
  rw [eq,hy] at H
  have he : edgeHeight b i d k (y (k.succAbove 0)) = y k := by
    rw [edgeHeight,div_eq_iff h]
    linarith
  rw [edgeGraph,he,eq]

end CFMPA.Density.Flux
