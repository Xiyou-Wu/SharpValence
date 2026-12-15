import Lean_Code.Foundations.Geometry.PieceChart

/-! Rotate a marked face to the last coordinate. In that ordering the
triangular frame allows the two blocks to use opposite last coordinates. -/
noncomputable section
namespace CFMP7.Frame
open Realization Spec

def reorder (A : Realization.Gram) (τ : Equiv.Perm Idx) : Realization.Gram where
  g i j := A.g (τ i) (τ j)
  diag _ := A.diag _
  symm _ _ := A.symm _ _
  off _ _ h := A.off _ _ (τ.injective.ne h)

variable {A B : Realization.Gram} {i : Idx} {σ : Equiv.Perm Idx}

theorem gram_det (A : Realization.Gram) : (Matrix.of A.g).det = -Δ (slots A) := by
  conv_lhs => rw [matrix_entries A]
  exact Gram.matrix_det _ _ _ _ _ _

theorem reordered (h : Ordinary A) (τ : Equiv.Perm Idx) : Ordinary (reorder A τ) := by
  have he : (Matrix.of (reorder A τ).g).det = (Matrix.of A.g).det :=
    Matrix.det_submatrix_equiv_self τ (Matrix.of A.g)
  rw [gram_det,gram_det,neg_inj] at he
  change 0 < Δ (slots (reorder A τ))
  rw [he]
  exact h

theorem reorder_form (A : Realization.Gram) (τ : Equiv.Perm Idx) (x y : Vec) :
    form (reorder A τ) (x ∘ τ) (y ∘ τ) = form A x y := by
  unfold form row
  conv_rhs => rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rhs; rw [← Equiv.sum_comp τ]
  rfl

def orderedFrame (h : Ordinary A) (τ : Equiv.Perm Idx) : Vec ≃ₗ[ℝ] V4 :=
  let L : Vec →ₗ[ℝ] V4 := (linear (slots (reorder A τ))).comp
    ({ toFun := fun x => x ∘ τ
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Vec →ₗ[ℝ] Vec)
  have hi : Function.Injective L := by
    intro x y he
    have hc : x ∘ τ = y ∘ τ := coords_injective (slots_pos _) (reordered h τ) he
    funext j
    obtain ⟨k,rfl⟩ := τ.surjective j
    exact congrFun hc k
  LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem ordered_form (h : Ordinary A) (τ : Equiv.Perm Idx) (x y : Vec) :
    lorentz (orderedFrame h τ x) (orderedFrame h τ y) = form A x y :=
  (coords_form (reordered h τ) (x ∘ τ) (y ∘ τ)).trans (reorder_form A τ x y)

theorem ordered_side (h : Ordinary A) (τ : Equiv.Perm Idx) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, orderedFrame h τ x 3 = c * x (τ 3) :=
  ⟨_, Real.sqrt_pos.mpr (div_pos (show 0 < Δ (slots (reorder A τ)) from reordered h τ)
    (D_pos (slots_pos (reorder A τ)))), fun _ => rfl⟩

def flip : V4 ≃ₗ[ℝ] V4 :=
  LinearEquiv.ofBijective (mirror south) (mirror_equiv _)

theorem flip_apply (x : V4) : flip x = ![x 0,x 1,x 2,-x 3] := by
  change mirror south x = _
  funext j
  fin_cases j <;> simp [mirror,south,lorentz] <;> try rfl
  change x 3 - 2 * x 3 = -x 3
  ring

theorem ordered_match (h : Ordinary A) (g : Ordinary B) (m : Matches A B i σ)
    (τ : Equiv.Perm Idx) (hi : τ 3 = i) {x : Vec} (hx : x i = 0) :
    flip (orderedFrame g (τ.trans σ) (move σ x)) = orderedFrame h τ x := by
  let a := slots (reorder A τ)
  let b := slots (reorder B (τ.trans σ))
  have he (k l : Idx) (hk : k ≠ 3) (hl : l ≠ 3) :
      edge (reorder B (τ.trans σ)) k l = edge (reorder A τ) k l := by
    subst i
    exact congrArg Neg.neg (m _ _ (τ.injective.ne hk) (τ.injective.ne hl))
  have h0 : b 0 = a 0 := he 0 1 (by decide) (by decide)
  have h1 : b 1 = a 1 := he 0 2 (by decide) (by decide)
  have h3 : b 3 = a 3 := he 1 2 (by decide) (by decide)
  have H : move σ x ∘ (τ.trans σ) = x ∘ τ := by funext j; simp
  change flip (coords b (move σ x ∘ (τ.trans σ))) = coords a (x ∘ τ)
  rw [H,flip_apply]
  funext j
  fin_cases j <;> simp [coords,hi,hx,S,D,h0,h1,h3]

end CFMP7.Frame
