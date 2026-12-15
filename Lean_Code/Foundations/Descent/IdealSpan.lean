import Lean_Code.Foundations.Descent.IdealRatio

/-! A spanning null family with preserved Gram products gives a linear
Lorentz map on the ambient space, even with infinitely many generators. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

variable {J : Type} {u v : J → V4}

private theorem extend_test (top : Submodule.span ℝ (Set.range u) = ⊤)
    {A B : V4 →ₗ[ℝ] V4} {x y : V4}
    (h : ∀ i, lorentz (A (u i)) x = lorentz (B (u i)) y) :
    ∀ z, lorentz (A z) x = lorentz (B z) y := by
  intro z
  have hz : z ∈ Submodule.span ℝ (Set.range u) := by rw [top]; trivial
  induction hz using Submodule.span_induction with
  | mem w hw => obtain ⟨i,rfl⟩ := hw; exact h i
  | zero => simp [lorentz]
  | add v w _ _ hv hw => rw [map_add,map_add,lorentz_add,lorentz_add,hv,hw]
  | smul a v _ hv => rw [map_smul,map_smul,lorentz_scale,lorentz_scale,hv]

theorem test_ext (top : Submodule.span ℝ (Set.range u) = ⊤) {x y : V4}
    (h : ∀ i, lorentz x (u i) = lorentz y (u i)) : x = y := by
  have he := extend_test top (A := LinearMap.id) (B := LinearMap.id) (x := x) (y := y)
    (fun i => (lorentz_swap _ x).trans ((h i).trans (lorentz_swap y _)))
  exact lorentz_ext fun z => (lorentz_swap _ _).trans ((he z.val).trans (lorentz_swap _ _))

theorem gram_extension (hu : Submodule.span ℝ (Set.range u) = ⊤)
    (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (h : ∀ i j, lorentz (v i) (v j) = lorentz (u i) (u j)) :
    ∃ A : V4 ≃ₗ[ℝ] V4, (∀ x y, lorentz (A x) (A y) = lorentz x y) ∧ ∀ i, A (u i) = v i := by
  have ex (x : V4) : ∃ y : V4, ∀ i, lorentz y (v i) = lorentz x (u i) := by
    have hx : x ∈ Submodule.span ℝ (Set.range u) := by rw [hu]; trivial
    induction hx using Submodule.span_induction with
    | mem w hw => obtain ⟨i,rfl⟩ := hw; exact ⟨v i,h i⟩
    | zero => exact ⟨0,fun _ => by simp [lorentz]⟩
    | add z w _ _ hz hw =>
      obtain ⟨x,hx⟩ := hz
      obtain ⟨y,hy⟩ := hw
      exact ⟨x+y,fun i => by rw [lorentz_add,lorentz_add,hx,hy]⟩
    | smul a z _ hz =>
      obtain ⟨y,hy⟩ := hz
      exact ⟨a • y,fun i => by rw [lorentz_scale,lorentz_scale,hy]⟩
  choose f hf using ex
  let L : V4 →ₗ[ℝ] V4 := {
    toFun := f
    map_add' := fun x y => test_ext hv (fun i => by rw [hf,lorentz_add,lorentz_add,hf,hf])
    map_smul' := fun a x => test_ext hv (fun i => by
      change lorentz (f (a • x)) _ = lorentz (a • f x) _
      rw [hf,lorentz_scale,lorentz_scale,hf])
  }
  have le (i) : L (u i) = v i := test_ext hv fun j => (hf (u i) j).trans (h i j).symm
  have iso (x y) : lorentz (L x) (L y) = lorentz x y := by
    refine extend_test hu (A := L) (B := LinearMap.id) (x := L y) (y := y) ?_ x
    intro i
    rw [le,lorentz_swap,LinearMap.id_apply,lorentz_swap (u i)]
    exact hf y i
  have inj : Function.Injective L := by
    intro x y he
    exact test_ext hu fun i => by rw [← iso,← iso y,he]
  exact ⟨LinearEquiv.ofBijective L ⟨inj,LinearMap.surjective_of_injective inj⟩,iso,le⟩

theorem scale_span (top : Submodule.span ℝ (Set.range v) = ⊤)
    {t : J → ℝ} (ht : ∀ i, 0 < t i) :
    Submodule.span ℝ (Set.range (fun i => t i • v i)) = ⊤ := by
  apply top_unique
  rw [← top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have h : t i • v i ∈ Submodule.span ℝ (Set.range (fun i => t i • v i)) :=
    Submodule.subset_span ⟨i,rfl⟩
  simpa only [inv_smul_smul₀ (ht i).ne'] using Submodule.smul_mem _ (t i)⁻¹ h

theorem ideal_extension {p q : J → Space}
    (hp : ∀ i, ∑ j, (p i j)^2 = 1) (hq : ∀ i, ∑ j, (q i j)^2 = 1)
    (ip : Function.Injective p) (iq : Function.Injective q)
    (sp : Submodule.span ℝ (Set.range (light ∘ p)) = ⊤)
    (sq : Submodule.span ℝ (Set.range (light ∘ q)) = ⊤)
    (cross : CrossRatios (distortion p q))
    {a b c : J} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ (A : V4 ≃ₗ[ℝ] V4) (t : J → ℝ), (∀ x y, lorentz (A x) (A y) = lorentz x y) ∧
      (∀ i, 0 < t i) ∧ ∀ i, A (light (p i)) = t i • light (q i) := by
  obtain ⟨t,ht,he⟩ := same_products hp hq ip iq cross ab ac bc
  obtain ⟨A,hA,hmap⟩ := gram_extension sp (scale_span sq ht) he
  exact ⟨A,t,hA,ht,hmap⟩

end
end CFMP7.Descent.Rigidity
