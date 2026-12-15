import Lean_Code.Foundations.Descent.VisualSeparation

noncomputable section
namespace CFMP7.Descent.Rigidity.Visual
open Spec Real

def R (x y : H) := C x y / (x.val 0 * y.val 0)

theorem Rpos (x y : H) : 0 < R x y :=
  div_pos (cpos _ _) (mul_pos x.property.2 y.property.2)

theorem Rmul (x y : H) : R x y * (x.val 0 * y.val 0) = C x y :=
  div_mul_cancel₀ _ (mul_pos x.property.2 y.property.2).ne'

theorem Rup (x y : H) : R x y ≤ 4 := by
  apply le_of_mul_le_mul_right _ (mul_pos x.property.2 y.property.2)
  rw [Rmul,← mul_assoc]
  exact (cheight _ _).2

theorem Rsymm (x y : H) : R x y = R y x := by unfold R; rw [csymm,mul_comm]

theorem Rdiag (x z : H) : R x x ≤ 2 * R x z := by
  have eq : C x x = 1 := by rw [C,(hyp_distance _ _).2,x.property.1,neg_neg]
  have h := (cheight z x).1
  rw [csymm] at h
  unfold R
  rw [eq]
  have px := x.property.2
  have pz := z.property.2
  field_simp
  linarith

theorem middle {K : Set H} (hk : Convex ℝ (klein '' K)) {x z : H} (hx : x ∈ K) (hz : z ∈ K) :
    ∃ a ∈ K, ∃ t : ℝ, 0 < t ∧ 2 * R x z ≤ t^2 ∧
      ∀ y, t * C a y = (R x y + R z y) * y.val 0 := by
  have px := x.property.2
  have pz := z.property.2
  obtain ⟨a,ha,t,ht,e⟩ := cone_iff.mpr hk x hx z hz (x.val 0)⁻¹ (z.val 0)⁻¹
    (by positivity) (by positivity) (by positivity)
  have lin (y) : t*C a y = (x.val 0)⁻¹ * C x y + (z.val 0)⁻¹ * C z y := by
    unfold C
    rw [(hyp_distance _ _).2,(hyp_distance _ _).2,(hyp_distance _ _).2]
    have he := congrArg (fun w => lorentz w y.val) e
    simp only [lorentz,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at he ⊢
    linear_combination -he
  have E (y) : t*C a y = (R x y + R z y)*y.val 0 := by
    rw [lin]
    unfold R
    have py := y.property.2
    field_simp
  refine ⟨a,ha,t,ht,?_,E⟩
  have self : C a a = 1 := by rw [C,(hyp_distance _ _).2,a.property.1,neg_neg]
  have H := lin a
  rw [self,mul_one,csymm x,csymm z] at H
  calc
    _ ≤ (R x x + R z x) + (R x z + R z z) := by
      rw [Rsymm z x]
      linarith [Rpos x x,Rpos z z]
    _ = (x.val 0)⁻¹ * (t*C a x) + (z.val 0)⁻¹ * (t*C a z) := by
      rw [E x,E z]
      field_simp
    _ = t^2 := by linear_combination -t * H

end CFMP7.Descent.Rigidity.Visual
