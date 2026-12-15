import Lean_Code.Proofs.Volume.StraightData
import Lean_Code.Foundations.Geometry.PieceChart

/-! Straightening into the possibly degenerate Gram block on four distinct
walls. Ordinary shape is not required for this containment. -/
noncomputable section
namespace CFMPA.Straight
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open scoped Classical

variable {I : Type} {n : I → V4}

def mixLinear (n : I → V4) (L : Idx → I) : Vec →ₗ[ℝ] V4 where
  toFun := mix n L
  map_add' x y := by simp [mix,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [mix,Finset.smul_sum,mul_smul]

theorem tile_aux (hn : WallNormals n)
    (hlt : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1)
    (L : Idx → I) (hi : Function.Injective L) :
    ∃ t : Tile n, t.label = L ∧ ∀ (x : H) (y : Vec), (∀ i, 0 ≤ y i) →
      x.val = mix n L y → x ∈ wallRegion n → x ∈ Set.range (t.point hn) := by
  let A : Realization.Gram :=
    ⟨fun i j => lorentz (n (L i)) (n (L j)),fun i => hn.1 _,fun i j => lorentz_swap _ _,
      fun i j ne => hlt _ _ (hi.ne ne)⟩
  let t : Tile n := {
    A := A
    F := mixLinear n L
    label := L
    col := fun i => by simp [mixLinear,mix,Pi.single_apply,ite_smul]
    gram := fun x y => by
      change lorentz (mix n L x) (mix n L y) = _
      rw [mix_dot,form]
      refine Finset.sum_congr rfl fun i _ => congrArg (x i * ·) ?_
      rw [lorentz_swap,mix_dot,row]
      exact Finset.sum_congr rfl fun j _ => congrArg (y j * ·) (lorentz_swap _ _) }
  refine ⟨t,rfl,?_⟩
  intro x y hy he hx
  change x.val = t.F y at he
  have sq : form t.A y y = -1 := by rw [← t.gram,← he,x.property.1]
  have cut (i : Idx) : row t.A y i ≤ 0 := by
    rw [← t.cut,← he,lorentz_swap]; exact hx _
  obtain ⟨z,hz⟩ := Frame.unproject y sq hy cut
  exact ⟨z,Subtype.ext (show t.F (Realization.normalize t.A z.val) = x.val by rw [hz,he])⟩

end CFMPA.Straight
