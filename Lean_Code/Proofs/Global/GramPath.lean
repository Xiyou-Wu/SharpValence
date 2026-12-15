import Lean_Code.Proofs.Global.FixedRegion
import Lean_Code.Proofs.Hessian.Matrices
import Lean_Code.Proofs.Global.Integral

/-! Identification of the moving matrix with the true metric tensor of a block. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian Real Set Filter Topology

theorem lengthGram_shape (x : Six) (hx : ∀ i, 0 < x i) :
    lengthGram x = Matrix.of (shape x hx).g := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [gram_diag,Matrix.of_apply,(shape x hx).diag]
  rw [gram_entry x i j he,Matrix.of_apply]
  simp [shape,he]

theorem gram_smooth (x v : Six) (i j : Idx) :
    ContDiff ℝ 1 (fun z : ℝ => lengthGram (x + z • v) i j) := by
  by_cases he : i = j
  · subst j
    simp only [gram_diag]
    exact contDiff_const
  simp only [gram_entry _ i j he, Real.cosh_eq]
  fun_prop

theorem gram_deriv (x v : Six) (i j : Idx) :
    HasDerivAt (fun z : ℝ => lengthGram (x + z • v) i j)
      (fderiv ℝ (fun y => lengthGram y i j) x v) 0 := by
  have hd : DifferentiableAt ℝ (fun y => lengthGram y i j) x := by
    by_cases he : i = j
    · subst j
      simp only [gram_diag]
      exact differentiableAt_const _
    simp only [gram_entry _ i j he, Real.cosh_eq]
    fun_prop
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv x v) (by simp)

theorem gram_start (x v : Six) (hx : ∀ i, 0 < x i) :
    lengthGram (x + (0:ℝ) • v) = Matrix.of (shape x hx).g := by
  simpa using lengthGram_shape x hx

theorem gram_variation (x v : Six) (hx : x ∈ domain) :
    let A := shape x hx.1
    let D : Mat := Matrix.of fun i j => fderiv ℝ (fun y => lengthGram y i j) x v
    HasDerivAt (fun z : ℝ => ∫ p in region A, raw (lengthGram (x + z • v)) p)
      (∫ p in region A, ∑ i, fieldD A (velocity A D) p i) 0 :=
  fixed_variation _ (ordinary_shape hx) _ _ _ (gram_start x v hx.1)
    (gram_deriv x v) (fun i j => (gram_smooth x v i j).contDiffAt)

end CFMPA.Density
