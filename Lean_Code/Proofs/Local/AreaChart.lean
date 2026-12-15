import Lean_Code.Proofs.Local.GluedArea

/-! R2 Lemma 7.2. A compact fundamental set suffices for finiteness.
On a lifted coordinate chart the transition to the inverse chart is the
identity, and the quotient measure is exactly the upstairs area. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane MeasureTheory Set Topology Filter

variable {Γ Y : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (h : Action Γ) (p : XY → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (hs : ∀ y, ∃ z : H, p z.val = y)
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w)

include h hp hs group in
omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem quotient_compact : IsCompact (univ : Set Y) := by
  obtain ⟨K,hK,hs'⟩ := h.compact
  have he : (fun x : H => p x.val) '' K = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨g,hg⟩ := hs' x
    exact ⟨g • x,hg,((group _ _).mpr ⟨g,rfl⟩).symm⟩
  rw [← he]
  exact hK.image hp.continuous

include hp hs in
omit [T2Space Y] in
theorem measure_charts (he : EqualArea p) (hc : IsCompact (univ : Set Y)) :
    ∃ μ : Measure Y, IsFiniteMeasure μ ∧ IsometricProjection μ p {z | 0 < z.2} := by
  have hl := CFMPA.Sharp.projection_local hp
  obtain ⟨V,μ,hV,_,fin,hμ⟩ := gluing p hl he hs hc
  refine ⟨μ,fin,?_⟩
  intro x hx
  obtain ⟨e,he',ee⟩ := hl x hx
  let u := e.source ∩ {z | 0 < z.2}
  have hu : IsOpen u := e.open_source.inter (isOpen_lt continuous_const continuous_snd)
  have hi : InjOn p u := by rw [ee]; exact e.injOn.mono inter_subset_left
  have hp' : LeftInvOn e.symm p u := by rw [ee]; exact fun _ hx => e.left_inv hx.1
  refine ⟨u,p '' u,e.symm,hu,⟨he',hx⟩,hl.continuousOn.mono inter_subset_right,hi,
    mapsTo_image _ _,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ hh
    rw [hp' hz,hp' hw] at hh
    exact congrArg p hh
  · intro t ht hm
    rw [hμ u hu (fun _ hz => hz.2) hi t ((subset_univ _).trans hV) ht hm]
    apply congrArg hyperbolic
    refine Subset.antisymm ?_ ?_
    · intro z hz
      exact ⟨p z,hz.1,hp' hz.2⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := ht hy
    rw [hp' hz]
    exact ⟨hy,hz⟩
  intro z hz
  have hq : (e.symm ∘ p) =ᶠ[𝓝 z] id := by
    filter_upwards [hu.mem_nhds hz] with w hw
    exact hp' hw
  refine ⟨hz.2,by rw [hq.self_of_nhds]; exact hz.2,
    differentiableAt_id.congr_of_eventuallyEq hq,?_⟩
  intro a b
  rw [hq.fderiv_eq,hq.self_of_nhds]
  simp

end CFMPA.Dir
