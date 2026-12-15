import Lean_Code.Proofs.Hessian.Response
import Lean_Code.Proofs.Global.GramPath
import Lean_Code.Proofs.Descent.Flux

/-! Tangential fields and the two types of incident walls.  We represent
covectors as rows, using symmetry to identify the resulting tangent row
with a vector. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian CFMPA.Global Real Filter Topology
open scoped Matrix

def normalD (D : Mat) : Wall → Vec
  | .inl _ => 0
  | .inr i => D i

def z (A : Realization.Gram) (D : Mat) (w : Wall) : Vec :=
  normal A w ᵥ* velocity A D - normalD D w

def raiseCov (A : Realization.Gram) (b : Vec) : Vec :=
  b ᵥ* (Matrix.of A.g)⁻¹

def proj (A : Realization.Gram) (D : Mat) (w : Wall) : ℝ :=
  normal A w ⬝ᵥ raiseCov A (z A D w) / (normal A w ⬝ᵥ raiseCov A (normal A w))

def u (A : Realization.Gram) (D : Mat) (w : Wall) : Vec :=
  raiseCov A (z A D w) - proj A D w • raiseCov A (normal A w)

theorem gramD_apply (x v : Six) (i j : Idx) :
    gramD x v i j = fderiv ℝ (fun y => lengthGram y i j) x v :=
  (Hessian.gram_deriv x v i j).unique (Density.gram_deriv x v i j)

private theorem side_raise (x : Six) (hx : x ∈ domain) (i : Idx) :
    let A := shape x hx.1
    raiseCov A (normal A (.inl i)) = -dualGram x i := by
  dsimp only [raiseCov,normal]
  rw [← lengthGram_shape, Matrix.neg_vecMul,Matrix.single_one_vecMul]
  rfl

private theorem cut_raise (x : Six) (hx : x ∈ domain) (i : Idx) :
    let A := shape x hx.1
    raiseCov A (normal A (.inr i)) = Pi.single i 1 := by
  have hh : lengthGram x * dualGram x = 1 := Matrix.mul_nonsing_inv _ (gram_unit x hx)
  change (Matrix.of (shape x hx.1).g) i ᵥ* (Matrix.of (shape x hx.1).g)⁻¹ = _
  rw [← lengthGram_shape]
  change (lengthGram x * dualGram x) i = _
  rw [hh]
  ext j
  simp [Matrix.one_apply,Pi.single_apply,eq_comm]

theorem normal_norm_pos (x : Six) (hx : x ∈ domain) (w : Wall) :
    let A := shape x hx.1
    0 < normal A w ⬝ᵥ raiseCov A (normal A w) := by
  cases w with
  | inl i =>
    dsimp only
    rw [side_raise x hx i]
    simpa [normal] using dualGram_diag_pos x hx i
  | inr i =>
    dsimp only
    rw [cut_raise x hx i]
    simp [normal,(shape x hx.1).diag]

theorem u_perp (x : Six) (hx : x ∈ domain) (v : Six) (w : Wall) :
    let A := shape x hx.1
    normal A w ⬝ᵥ u A (gramD x v) w = 0 := by
  dsimp only [u,proj]
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ (normal_norm_pos x hx w).ne',
    sub_self]

private theorem raised_eval (x : Six) (hx : x ∈ domain) (b p : Vec) :
    let A := shape x hx.1
    raiseCov A b ⬝ᵥ (Matrix.of A.g) *ᵥ p = b ⬝ᵥ p := by
  dsimp only [raiseCov]
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,← lengthGram_shape,
    Matrix.nonsing_inv_mul _ (gram_unit x hx),Matrix.vecMul_one]

theorem u_form (x : Six) (hx : x ∈ domain) (v : Six) (w : Wall) (p : Vec)
    (hp : normal (shape x hx.1) w ⬝ᵥ p = 0) :
    let A := shape x hx.1
    form A (u A (gramD x v) w) p = z A (gramD x v) w ⬝ᵥ p := by
  dsimp only [u]
  rw [form_matrix,sub_dotProduct,smul_dotProduct,raised_eval x hx,raised_eval x hx,
    hp,smul_zero,sub_zero]

private theorem dual_sym (x : Six) (hx : x ∈ domain) (i j : Idx) :
    dualGram x j i = dualGram x i j := by
  have e : (lengthGram x)ᵀ = lengthGram x := by
    rw [lengthGram_shape x hx.1]
    ext a b
    exact (shape x hx.1).symm b a
  change ((lengthGram x)⁻¹)ᵀ i j = _
  rw [Matrix.transpose_nonsing_inv,e]
  rfl

private theorem dualD_sym (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx) :
    dualD x v j i = dualD x v i j := by
  apply (dual_deriv x hx v j i).unique
  apply (dual_deriv x hx v i j).congr_of_eventuallyEq
  have ht : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ domain :=
    (line_deriv x v).continuousAt.eventually (open_domain.eventually_mem (by simpa using hx))
  exact ht.mono fun _ h => dual_sym _ h i j

private theorem velocity_dual (x : Six) (hx : x ∈ domain) (v : Six) :
    velocity (shape x hx.1) (gramD x v) * dualGram x = (1/2 : ℝ) • (-dualD x v) := by
  have hh : dualGram x * lengthGram x = 1 := Matrix.nonsing_inv_mul _ (gram_unit x hx)
  have he := congrArg (fun A : M4 => dualGram x * A) (gram_product x hx v)
  simp only [mul_add,← mul_assoc,hh,one_mul,mul_zero] at he
  rw [velocity,← lengthGram_shape,Matrix.smul_mul]
  exact congrArg (fun A : M4 => (1/2 : ℝ) • A) (eq_neg_of_add_eq_zero_left he)

private theorem z_side (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx) :
    let A := shape x hx.1
    raiseCov A (z A (gramD x v) (.inl i)) j = dualD x v i j / 2 := by
  dsimp only [raiseCov,z,normal,normalD]
  rw [sub_zero,← lengthGram_shape,Matrix.vecMul_vecMul,← dualGram,velocity_dual x hx v,
    Matrix.neg_vecMul,Matrix.single_one_vecMul]
  simp [Matrix.row,div_eq_mul_inv,mul_comm]

private theorem side_eval (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx) :
    let A := shape x hx.1
    normal A (.inl j) ⬝ᵥ u A (gramD x v) (.inl i) =
      -(dualD x v i j / 2) + (dualD x v i i / 2 / dualGram x i i) * dualGram x i j := by
  dsimp only [u,proj]
  rw [side_raise x hx i]
  simp [normal,dotProduct_smul,z_side x hx v]
  ring

theorem side_side (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx) (hne : i ≠ j) :
    let A := shape x hx.1
    let D := gramD x v
    let H := dualGram x
    normal A (.inl j) ⬝ᵥ u A D (.inl i) + normal A (.inl i) ⬝ᵥ u A D (.inl j) =
      -√(H i i*H j j-H i j^2) * fderiv ℝ angle x v (oppSlot i j) := by
  dsimp only
  rw [side_eval x hx v i j,side_eval x hx v j i,dualD_sym x hx v i j,dual_sym x hx i j,
    neg_mul,← deriv_dualGram x hx v i j hne]
  ring

private theorem cut_raise_z (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx) :
    let A := shape x hx.1
    raiseCov A (z A (gramD x v) (.inr i)) j = -((gramD x v * dualGram x) i j / 2) := by
  let A := shape x hx.1
  let D := gramD x v
  have he : Matrix.of A.g * velocity A D = (1/2 : ℝ) • D := by
    unfold velocity A
    rw [Matrix.mul_smul,← mul_assoc,← lengthGram_shape,Matrix.mul_nonsing_inv _ (gram_unit x hx),one_mul]
  have hv : z A D (.inr i) = (1/2 : ℝ) • D i - D i := by
    unfold z
    congr 1
    exact congrArg (fun B : M4 => B i) he
  change raiseCov A (z A D (.inr i)) j = -((D * dualGram x) i j / 2)
  rw [hv,raiseCov,Matrix.sub_vecMul, Matrix.smul_vecMul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  unfold A
  rw [← lengthGram_shape]
  change 1 / 2 * (D * dualGram x) i j - (D * dualGram x) i j = _
  ring

private theorem side_on_cut (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx)
    (hne : i ≠ j) :
    let A := shape x hx.1
    normal A (.inl i) ⬝ᵥ u A (gramD x v) (.inr j) = (gramD x v * dualGram x) j i / 2 := by
  dsimp only [u]
  rw [cut_raise x hx j]
  simp [normal,cut_raise_z x hx v,Pi.single_eq_of_ne hne.symm]

private theorem cut_on_side (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx)
    (hne : i ≠ j) :
    let A := shape x hx.1
    normal A (.inr j) ⬝ᵥ u A (gramD x v) (.inl i) = (lengthGram x * dualD x v) j i / 2 := by
  have h1 : normal (shape x hx.1) (.inr j) = lengthGram x j := by
    rw [lengthGram_shape x hx.1]; rfl
  have h2 : lengthGram x j ⬝ᵥ dualGram x i = 0 := by
    have gh : lengthGram x * dualGram x = 1 := Matrix.mul_nonsing_inv _ (gram_unit x hx)
    have h := congrArg (fun B : M4 => B j i) gh
    simp only [Matrix.mul_apply,Matrix.one_apply,if_neg hne.symm] at h
    unfold dotProduct
    simpa only [dual_sym x hx i] using h
  dsimp only [u]
  rw [h1,side_raise x hx i,dotProduct_sub,dotProduct_smul,dotProduct_neg,h2,
    neg_zero,smul_zero,sub_zero]
  rw [dotProduct,Matrix.mul_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [z_side x hx v,dualD_sym x hx v i k,mul_div_assoc]

theorem side_cut (x : Six) (hx : x ∈ domain) (v : Six) (i j : Idx) (hne : i ≠ j) :
    let A := shape x hx.1
    let D := gramD x v
    normal A (.inr j) ⬝ᵥ u A D (.inl i) + normal A (.inl i) ⬝ᵥ u A D (.inr j) = 0 := by
  dsimp only
  rw [cut_on_side x hx v i j hne,side_on_cut x hx v i j hne,add_comm,← add_div,
    ← Matrix.add_apply,gram_product x hx v,Matrix.zero_apply,zero_div]

end CFMPA.Density.Flux
