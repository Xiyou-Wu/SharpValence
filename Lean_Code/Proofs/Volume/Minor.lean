import Lean_Code.Proofs.Volume.EdgeIntegral
import Lean_Code.Proofs.Hessian.Matrices

/-! Second complementary principal minors of the inverse length Gram
matrix and the resulting one-dimensional projective density integral. -/
noncomputable section
namespace CFMPA.Volume
open Real CFMP7 CFMP7.Cell CFMPA.Hessian

theorem denom_difference (x : Six) (k : Fin 6) :
    denom x k - numerator x k ^ 2 = sinh (x k)^2 * discr x := by
  let v := picks x k
  have he : v 0 = cosh (x k) := by simp [v,picks,base_zero]
  have hd : Local.disc v = discr x := Local.disc_perm (cosh ∘ x) k
  change Gram.face (v 0) (v 1) (v 3) * Gram.face (v 0) (v 2) (v 4) -
    (Gram.num (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))^2 = _
  rw [Gram.gram,← hd,Real.sinh_sq,← he]
  rfl

theorem dual_minor (x : Six) (hx : x ∈ domain) (i j : Fin 4) (hne : i ≠ j) :
    let H := dualGram x
    H i i * H j j - H i j ^ 2 = (Real.sinh (x (oppSlot i j))) ^ 2 / discr x := by
  dsimp only
  rw [dual_cofactor,dual_cofactor,dual_cofactor,div_mul_div_comm,neg_mul_neg,
    cofactor_denominator x i j hne,cofactor_numerator x i j hne,div_pow,neg_sq,
    ← sq,← sub_div,denom_difference]
  have hp := discr_pos x hx
  field_simp

theorem edge_factor_cancel (x : Six) (hx : x ∈ domain) (i j : Fin 4) (hne : i ≠ j) :
    let H := dualGram x
    √(discr x) * √(H i i * H j j - H i j ^ 2) = Real.sinh (x (oppSlot i j)) := by
  dsimp only
  rw [dual_minor x hx i j hne,← Real.sqrt_mul (discr_pos x hx).le,
    mul_div_cancel₀ _ (discr_pos x hx).ne',Real.sqrt_sq (Real.sinh_pos_iff.mpr (hx.1 _)).le]

theorem edge_exact (x : Six) (hx : x ∈ domain) (i j : Fin 4) (hne : i ≠ j) :
    let H := dualGram x
    let a := Real.cosh (x (oppSlot i j))
    √(discr x) * √(H i i * H j j - H i j ^ 2) *
      (∫ u in (1/(1+a))..(a/(1+a)), 1/edgeQ a u) = x (oppSlot i j) := by
  dsimp only
  rw [edge_factor_cancel x hx i j hne,edge_integral (hx.1 _),
    mul_div_cancel₀ _ (Real.sinh_pos_iff.mpr (hx.1 _)).ne']

end CFMPA.Volume
