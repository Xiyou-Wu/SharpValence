import Lean_Code.Foundations.Descent.Rigidity

/-! R1 §7. Extend an actual ambient isometry to a time-preserving
Lorentz linear map using a rational frame on the future hyperboloid. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

theorem lorentz_swap (x y : V4) : lorentz x y = lorentz y x := by
  unfold lorentz
  ring

theorem lorentz_add (x y z : V4) : lorentz (x+y) z = lorentz x z + lorentz y z := by
  simp only [lorentz, Pi.add_apply]
  ring

theorem lorentz_scale (a : ℝ) (x y : V4) :
    lorentz (a • x) y = a * lorentz x y := by
  simp only [lorentz, Pi.smul_apply, smul_eq_mul]
  ring

@[local simp] private theorem vec2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
@[local simp] private theorem vec3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl

private def e0 : H := ⟨![1,0,0,0], by norm_num [lorentz]⟩
private def e1 : H := ⟨![5/4,3/4,0,0], by norm_num [lorentz]⟩
private def e2 : H := ⟨![5/4,0,3/4,0], by norm_num [lorentz]⟩
private def e3 : H := ⟨![5/4,0,0,3/4], by norm_num [lorentz]⟩

private def extend (G : H ≃ H) (x : V4) : V4 :=
  (x 0 - (5/3)*(x 1 + x 2 + x 3)) • (G e0).val +
    ((4/3)*x 1) • (G e1).val + ((4/3)*x 2) • (G e2).val + ((4/3)*x 3) • (G e3).val

theorem lorentz_ext {x y : V4} (eq : ∀ z : H, lorentz x z.val = lorentz y z.val) :
    x = y := by
  have h0 := eq e0
  have h1 := eq e1
  have h2 := eq e2
  have h3 := eq e3
  norm_num [e0, e1, e2, e3, lorentz] at h0 h1 h2 h3
  funext i
  fin_cases i
  · exact h0
  · change x 1 = y 1
    linarith
  · change x 2 = y 2
    linarith
  · change x 3 = y 3
    linarith

private theorem frame (x y : V4) :
    (x 0 - 5/3*(x 1+x 2+x 3)) * lorentz e0.val y +
    4/3*x 1 * lorentz e1.val y + 4/3*x 2 * lorentz e2.val y +
    4/3*x 3 * lorentz e3.val y = lorentz x y := by
  norm_num [e0, e1, e2, e3, lorentz]
  ring

theorem linear_extension {d : H → H → ℝ} (hd : Distance d)
    (G : H ≃ H) (isoG : ∀ x y, d (G x) (G y) = d x y) :
    ∃ A : V4 →ₗ[ℝ] V4, (∀ x y, lorentz (A x) (A y) = lorentz x y) ∧
      ∀ x, (G x).val = A x.val := by
  have hg (x y : H) : lorentz (G x).val (G y).val = lorentz x.val y.val := by
    have eq := (hd (G x) (G y)).2
    rw [isoG, (hd x y).2] at eq
    exact (neg_inj.mp eq).symm
  have pairing (x : V4) (y : H) : lorentz (extend G x) (G y).val = lorentz x y.val := by
    simp only [extend, lorentz_add, lorentz_scale, hg]
    exact frame _ _
  have extG (x y : V4)
      (h : ∀ z : H, lorentz x (G z).val = lorentz y (G z).val) : x = y := by
    apply lorentz_ext
    intro w
    obtain ⟨z, rfl⟩ := G.surjective w
    exact h z
  let A : V4 →ₗ[ℝ] V4 := {
    toFun := extend G
    map_add' := by
      intro x y
      apply extG
      intro z
      rw [pairing, lorentz_add, lorentz_add, pairing, pairing]
    map_smul' := by
      intro a x
      change extend G (a • x) = a • extend G x
      apply extG
      intro z
      rw [pairing, lorentz_scale, lorentz_scale, pairing]
  }
  refine ⟨A, ?_, ?_⟩
  · intro x y
    change lorentz (extend G x) (extend G y) = lorentz x y
    have rev (w : H) : lorentz (G w).val (extend G y) = lorentz w.val y := by
      rw [lorentz_swap, pairing, lorentz_swap]
    conv_lhs => arg 1; unfold extend
    simp only [lorentz_add, lorentz_scale, rev]
    exact frame _ _
  · intro x
    exact extG _ _ (fun z => (hg x z).trans (pairing _ _).symm)

end
end CFMP7.Descent.Rigidity


