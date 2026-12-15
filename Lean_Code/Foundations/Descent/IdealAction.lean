import Lean_Code.Foundations.Descent.IdealSpan

/-! The sign of the time coordinate is detected using a single null
direction. This gives a genuine ambient isometry of the hyperboloid. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

theorem light_sign {x : V4} {u : Space} (hx : lorentz x x = -1)
    (hu : ∑ i, u i^2 = 1) : 0 < x 0 ↔ lorentz (light u) x < 0 := by
  let a := u 0*x 1 + u 1*x 2 + u 2*x 3
  have sq : a^2 < (x 0)^2 := by
    have hh : a^2 + (u 0*x 2 - u 1*x 1)^2 + (u 0*x 3 - u 2*x 1)^2 +
        (u 1*x 3 - u 2*x 2)^2 = (x 0)^2 - 1 := by
      rw [Fin.sum_univ_three] at hu
      unfold lorentz at hx
      unfold a
      linear_combination ((x 1)^2 + (x 2)^2 + (x 3)^2) * hu + hx
    linarith [sq_nonneg (u 0*x 2 - u 1*x 1),sq_nonneg (u 0*x 3 - u 2*x 1),
      sq_nonneg (u 1*x 3 - u 2*x 2)]
  have he : lorentz (light u) x = a-x 0 := by
    change -(1*x 0)+u 0*x 1+u 1*x 2+u 2*x 3 = _
    unfold a
    ring
  rw [he]
  constructor <;> intro h <;> nlinarith

theorem ambient_of_light (A : V4 ≃ₗ[ℝ] V4) (hA : ∀ x y, lorentz (A x) (A y) = lorentz x y)
    {u v : Space} (hu : ∑ i, u i^2 = 1) (hv : ∑ i, v i^2 = 1)
    {r : ℝ} (hr : 0 < r) (he : A (light u) = r • light v) :
    ∃ G : H ≃ H, ∀ x, (G x).val = A x.val := by
  have iff' (x : V4) :
      lorentz x x = -1 ∧ 0 < x 0 ↔ lorentz (A x) (A x) = -1 ∧ 0 < (A x) 0 := by
    rw [hA]
    refine and_congr_right fun hx => ?_
    have h := hA (light u) x
    rw [he,lorentz_scale] at h
    rw [light_sign hx hu,light_sign ((hA x x).trans hx) hv,← h]
    constructor
    · intro h'
      by_contra! h''
      exact h'.not_ge (mul_nonneg hr.le h'')
    · exact mul_neg_of_pos_of_neg hr
  let G : H ≃ H := {
    toFun := fun x => ⟨A x.val,(iff' x.val).mp x.property⟩
    invFun := fun y => ⟨A.symm y.val,(iff' _).mpr (by rw [A.apply_symm_apply]; exact y.property)⟩
    left_inv := fun _ => Subtype.ext (A.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (A.apply_symm_apply _)
  }
  exact ⟨G,fun _ => rfl⟩

theorem ambient_distance {d : H → H → ℝ} (hd : Distance d)
    (A : V4 ≃ₗ[ℝ] V4) (hA : ∀ x y, lorentz (A x) (A y) = lorentz x y)
    (G : H ≃ H) (hG : ∀ x, (G x).val = A x.val) (x y : H) :
    d (G x) (G y) = d x y := by
  have e : Real.cosh (d (G x) (G y)) = Real.cosh (d x y) := by
    rw [(hd (G x) (G y)).2,(hd x y).2,hG,hG,hA]
  have hx := (hd (G x) (G y)).1
  have hy := (hd x y).1
  exact le_antisymm (le_of_not_gt fun h => e.not_gt ((cosh_lt hy hx).mpr h))
    (le_of_not_gt fun h => e.not_lt ((cosh_lt hx hy).mpr h))

/-- An incidence statement on the ideal boundary is a linear equation
on all finite points spanned by that circle. -/
def CircleSpan {J : Type} (p : J → Space) (n : V4) : Prop :=
  ∀ x ∈ plane n, x.val ∈ Submodule.span ℝ
    {v : V4 | ∃ i, v = light (p i) ∧ lorentz v n = 0}

theorem map_circle {J : Type} {p q : J → Space} {n m : V4}
    (A : V4 ≃ₗ[ℝ] V4) {t : J → ℝ} (ht : ∀ i, 0 < t i)
    (he : ∀ i, A (light (p i)) = t i • light (q i))
    (sp : CircleSpan p n) (sq : CircleSpan q m)
    (mark : ∀ i, lorentz (light (p i)) n = 0 ↔ lorentz (light (q i)) m = 0)
    (G : H ≃ H) (hG : ∀ x, (G x).val = A x.val) : G '' plane n = plane m := by
  have aux {a b : J → Space} {r s : V4} {L : V4 ≃ₗ[ℝ] V4} {f : J → ℝ}
      (sf : CircleSpan a r) (map : ∀ i, L (light (a i)) = f i • light (b i))
      (hb : ∀ i, lorentz (light (a i)) r = 0 → lorentz (light (b i)) s = 0)
      {x : H} (hx : x ∈ plane r) : lorentz (L x.val) s = 0 := by
    have h := sf x hx
    generalize x.val = v at h ⊢
    induction h using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl,hi⟩ := hw
      rw [map,lorentz_scale,hb i hi,mul_zero]
    | zero => simp [lorentz]
    | add z w _ _ hz hw => rw [map_add,lorentz_add,hz,hw,add_zero]
    | smul a z _ hz => rw [map_smul,lorentz_scale,hz,mul_zero]
  ext y
  rw [Equiv.image_eq_preimage_symm]
  change G.symm y ∈ plane n ↔ y ∈ plane m
  constructor
  · intro hy
    have h := aux sp he (fun i => (mark i).mp) hy
    rw [← hG,G.apply_symm_apply] at h
    exact h
  · intro hy
    have rev (i) : A.symm (light (q i)) = (t i)⁻¹ • light (p i) := by
      apply A.injective
      rw [A.apply_symm_apply,map_smul,he,inv_smul_smul₀ (ht i).ne']
    change lorentz (G.symm y).val n = 0
    have inv : (G.symm y).val = A.symm y.val := by
      apply A.injective
      rw [← hG,G.apply_symm_apply,A.apply_symm_apply]
    rw [inv]
    exact aux sq rev (fun i => (mark i).mpr) hy

end
end CFMP7.Descent.Rigidity
