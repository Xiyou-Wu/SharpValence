import Lean_Code.Proofs.Cover.Slits

/-! Covering-map lifting over a punctured ball, using the two explicit
contractible slits and uniqueness on their connected overlap. -/
noncomputable section
namespace CFMPA.Cover.Slits
open CFMPA.Sharp Set Metric
open scoped Classical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set X}
  {f : Y → X} {g : R3 → X}

theorem lift_one (cov : IsCoveringMapOn f D) {U : Set R3} [ContractibleSpace U]
    (ho : IsOpen U) (hc : ContinuousOn g U) (hm : MapsTo g U D) {a : R3}
    (ha : a ∈ U) {y : Y} (hy : f y = g a) :
    ∃ s : R3 → Y, ContinuousOn s U ∧ s a = y ∧ ∀ z ∈ U, f (s z) = g z := by
  letI := ho.locPathConnectedSpace
  let k : C(U,X) := ⟨U.restrict g,hc.restrict⟩
  obtain ⟨u,⟨he,h⟩,_⟩ := cov.existsUnique_continuousMap_lifts k (a₀ := ⟨a,ha⟩) hy
    (fun z => hm z.property)
  let s : R3 → Y := fun z => if hz : z ∈ U then u ⟨z,hz⟩ else y
  have hs (z) (hz : z ∈ U) : s z = u ⟨z,hz⟩ := dif_pos hz
  refine ⟨s,continuousOn_iff_continuous_restrict.mpr ?_,(hs a ha).trans he,fun z hz => ?_⟩
  · exact (show U.restrict s = ⇑u from funext (fun z => hs z z.property)).symm ▸ u.continuous
  rw [hs z hz]
  exact congrFun h ⟨z,hz⟩

theorem agree (cov : IsCoveringMapOn f D) {U : Set R3} (hp : IsPreconnected U)
    (hm : MapsTo g U D) {s t : R3 → Y} (hs : ContinuousOn s U) (ht : ContinuousOn t U)
    (he : ∀ z ∈ U, f (s z) = g z) (he' : ∀ z ∈ U, f (t z) = g z)
    {a : R3} (ha : a ∈ U) (h : s a = t a) : EqOn s t U := by
  letI := isPreconnected_iff_preconnectedSpace.mp hp
  let p : U → ↥(f ⁻¹' D) := fun z => ⟨s z,show f (s z) ∈ D by rw [he _ z.property];exact hm z.property⟩
  let q : U → ↥(f ⁻¹' D) := fun z => ⟨t z,show f (t z) ∈ D by rw [he' _ z.property];exact hm z.property⟩
  have H : p = q := cov.isCoveringMap_restrictPreimage.eq_of_comp_eq
    (hs.restrict.subtype_mk _) (ht.restrict.subtype_mk _)
    (funext fun z => Subtype.ext ((he z z.property).trans (he' z z.property).symm))
    ⟨a,ha⟩ (Subtype.ext h)
  exact fun z hz => congrArg Subtype.val (congrFun H ⟨z,hz⟩)

theorem punctured_lift (hf : Function.Surjective f) (cov : IsCoveringMapOn f D)
    {r : ℝ} (hr : 0 < r) (hc : ContinuousOn g (ball 0 r \ {0}))
    (hm : MapsTo g (ball 0 r \ {0}) D) :
    ∃ s : R3 → Y, ContinuousOn s (ball 0 r \ {0}) ∧ ∀ z ∈ ball 0 r \ {0}, f (s z) = g z := by
  let c := r/2
  have hp : 0 < c := by unfold c; linarith
  have hl : c < r := by unfold c; linarith
  let A := slit r 2 c
  let B := slit r 2 (-c)
  have hA : IsOpen A := slit_open _ _ _
  have hB : IsOpen B := slit_open _ _ _
  letI : ContractibleSpace A := slit_contract 2 hp.ne' (by rwa [abs_of_pos hp])
  letI : ContractibleSpace B := slit_contract 2 (neg_ne_zero.mpr hp.ne')
    (by rwa [abs_neg,abs_of_pos hp])
  obtain ⟨⟨a,ha⟩,hp'⟩ := overlap hp hl
  obtain ⟨y,hy⟩ := hf (g a)
  rw [← slit_union hp] at hc hm ⊢
  obtain ⟨s,hs,hs',hsf⟩ := lift_one cov hA (hc.mono subset_union_left)
    (hm.mono_left subset_union_left) ha.1 hy
  obtain ⟨t,ht,ht',htf⟩ := lift_one cov hB (hc.mono subset_union_right)
    (hm.mono_left subset_union_right) ha.2 hy
  have same := agree cov hp' (hm.mono_left (inter_subset_left.trans subset_union_left))
    (hs.mono inter_subset_left) (ht.mono inter_subset_right)
    (fun z hz => hsf z hz.1) (fun z hz => htf z hz.2) ha (hs'.trans ht'.symm)
  let u := fun z => if z ∈ A then s z else t z
  have hu : EqOn u s A := fun _ hz => if_pos hz
  have hv : EqOn u t B := by
    intro z hz
    by_cases h : z ∈ A
    · exact (hu h).trans (same ⟨h,hz⟩)
    exact if_neg h
  refine ⟨u,(hs.congr hu).union_of_isOpen (ht.congr hv) hA hB,?_⟩
  rintro z (h|h)
  · exact (congrArg f (hu h)).trans (hsf z h)
  exact (congrArg f (hv h)).trans (htf z h)

end CFMPA.Cover.Slits
