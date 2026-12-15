import Lean_Code.Foundations.Winding.PunctureCube

/-! R2. Transfer puncture lifts to the barycentric realization using the
actual homeomorphism in Qualified. -/
namespace CFMP7.Winding.Puncture
open Real Ball Set Filter Metric
open scoped unitInterval Topology Classical
noncomputable section

theorem local_lift {X : Type} [TopologicalSpace X] (e : X ≃ₜ ↥cube) {x : X}
    {f : X → ℂ} (hf : Continuous f) (hn : ∀ᶠ y in 𝓝 x, y ≠ x → f y ≠ 0) :
    ∃ (s : Set X) (g : X → ℝ), s ∈ 𝓝 x ∧ ContinuousOn g (s \ {x}) ∧
      ∀ y ∈ s \ {x}, (g y : Angle) = ((f y).arg : Angle) := by
  let p := (e x).val
  have he : ∀ᶠ y in 𝓝 (e x), e.symm y ≠ x → f (e.symm y) ≠ 0 :=
    (e.symm.continuous.tendsto (e x)).eventually (by simpa using hn)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  let F (z : V3) := if hz : z ∈ cube then f (e.symm ⟨z,hz⟩) else 0
  have hf' : ContinuousOn F cube := by
    apply continuousOn_iff_continuous_restrict.mpr
    have h : cube.restrict F = fun y => f (e.symm y) := by
      ext y
      simp [F,y.property]
    rw [h]
    exact hf.comp e.symm.continuous
  let U := (cube ∩ ball p r) \ {p}
  have hz : ∀ z ∈ U, F z ≠ 0 := by
    intro z h
    let y : ↥cube := ⟨z,h.1.1⟩
    have hne : e.symm y ≠ x := by
      intro hk
      have hh := e.symm_apply_eq.mp hk
      exact h.2 (congrArg Subtype.val hh)
    unfold F
    rw [dif_pos h.1.1]
    exact hsub (show y ∈ ball (e x) r from h.1.2) hne
  obtain ⟨u,hu,hu'⟩ := lift_cube (e x).property hr
    (hf'.mono (show U ⊆ cube from fun _ h => h.1.1)) hz
  let v := fun y => (e y).val
  have hv : Continuous v := continuous_subtype_val.comp e.continuous
  let s := v ⁻¹' ball p r
  have hm : MapsTo v (s \ {x}) U := by
    rintro y ⟨hy,hne⟩
    exact ⟨⟨(e y).property,hy⟩,fun h => hne (e.injective (Subtype.ext h))⟩
  refine ⟨s,u ∘ v,(hv.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)),
    hu.comp hv.continuousOn hm,?_⟩
  intro y hy
  rw [Function.comp_apply,hu' _ (hm hy)]
  simp [F,v,(e y).property]

end
end CFMP7.Winding.Puncture
