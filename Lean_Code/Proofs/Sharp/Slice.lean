import Lean_Code.Proofs.Sharp.Measured

/-! Regular-value degree without using homology. Inverse branches near
a target point enumerate exactly the nearby triangle fibers. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] {p : Plane → Y}

structure Branches (p : Plane → Y) where
  sectionAt : Plane → Y → Plane
  value : ∀ z, 0 < z.2 → sectionAt z (p z) = z
  cont : ∀ z, 0 < z.2 → ContinuousAt (sectionAt z) (p z)
  right : ∀ z, 0 < z.2 → ∀ᶠ b in 𝓝 (p z), p (sectionAt z b) = b
  left : ∀ z, 0 < z.2 → ∀ᶠ u in 𝓝 z, sectionAt z (p u) = u

theorem branches_exist (hp : IsLocalHomeomorphOn p {z | 0 < z.2}) :
    Nonempty (Branches p) := by
  choose e he using hp
  let s (z : Plane) := if h : 0 < z.2 then ⇑(e z h).symm else fun _ => z
  refine ⟨⟨s,?_,?_,?_,?_⟩⟩ <;> intro z hz <;>
    simp only [s,dif_pos hz,(he z hz).2]
  · exact (e z hz).left_inv (he z hz).1
  · exact (e z hz).symm.continuousAt ((e z hz).map_source (he z hz).1)
  · filter_upwards [(e z hz).open_target.mem_nhds ((e z hz).map_source (he z hz).1)]
      with b hb
    exact (e z hz).right_inv hb
  · filter_upwards [(e z hz).open_source.mem_nhds (he z hz).1] with u hu
    exact (e z hz).left_inv hu

variable [T2Space Y] (hp : IsLocalHomeomorphOn p {z | 0 < z.2}) (s : Branches p)

include hp in
theorem fiber_onto (t : Triangle) (y : Y) :
    ∀ᶠ b in 𝓝 y, ∀ z ∈ fiber p t.points b,
      ∃ w ∈ fiber p t.points y, s.sectionAt w b = z := by
  let q : t.points → Y := fun z => p z
  have hc : Continuous q := continuousOn_iff_continuous_restrict.mp
    (hp.continuousOn.mono (fun _ hz => t.positive hz))
  letI : CompactSpace t.points := isCompact_iff_compactSpace.mp t.compact
  have he : ∀ᶠ b in 𝓝 y, ∀ z ∈ q ⁻¹' {b}, ∃ w ∈ fiber p t.points y,
      s.sectionAt w (q z) = z.val := by
    refine hc.isClosedMap.eventually_nhds_fiber _ ?_
    intro z hz
    filter_upwards [continuous_subtype_val.continuousAt (x := z) (s.left _ (t.positive z.property))]
      with u hu
    exact ⟨z.val,⟨z.property,hz⟩,hu⟩
  filter_upwards [he] with b hb
  rintro z ⟨hz,heq⟩
  obtain ⟨w,hw,hh⟩ := hb ⟨z,hz⟩ heq
  exact ⟨w,hw,(congrArg (s.sectionAt w) (show p z = b from heq)).symm.trans hh⟩

omit [T2Space Y] in
theorem fiber_inj (t : Triangle) (y : Y) (hf : (fiber p t.points y).Finite) :
    ∀ᶠ b in 𝓝 y, InjOn (fun z => s.sectionAt z b) (fiber p t.points y) := by
  simp only [InjOn,eventually_all_finite hf]
  intro z hz w hw
  have hc (z) (h : z ∈ fiber p t.points y) :
      ContinuousAt (s.sectionAt z) y ∧ s.sectionAt z y = z := by
    rw [← show p z = y from h.2]
    exact ⟨s.cont _ (t.positive h.1),s.value _ (t.positive h.1)⟩
  by_cases e : z = w
  · exact Eventually.of_forall fun _ _ => e
  have he : ∀ᶠ b in 𝓝 y, s.sectionAt z b ≠ s.sectionAt w b :=
    (((hc z hz).1.sub (hc w hw).1).eventually_ne
      (by rw [(hc z hz).2,(hc w hw).2]; exact sub_ne_zero.mpr e)).mono
      (fun _ h => sub_ne_zero.mp h)
  exact he.mono fun _ h h' => (h h').elim

include hp in
theorem fiber_sum (t : Triangle) (y : Y) [Fintype (fiber p t.points y)] :
    ∀ᶠ b in 𝓝 y, count p t.points b =
      ∑ z : fiber p t.points y, if s.sectionAt z.val b ∈ t.points then (1:ℝ) else 0 := by
  have hf : (fiber p t.points y).Finite := toFinite _
  have hr : ∀ᶠ b in 𝓝 y, ∀ z ∈ fiber p t.points y, p (s.sectionAt z b) = b := by
    refine (eventually_all_finite hf).mpr fun z hz => ?_
    have H := s.right z (t.positive hz.1)
    rwa [show p z = y from hz.2] at H
  filter_upwards [fiber_onto hp s t y,fiber_inj s t y hf,hr] with b hon hin hr
  let D := Finset.univ.filter (fun z : fiber p t.points y => s.sectionAt z.val b ∈ t.points)
  let r : fiber p t.points y → Plane := fun z => s.sectionAt z.val b
  have hi : InjOn r D := fun z _ w _ h => Subtype.ext (hin z.property w.property h)
  have he : r '' D = fiber p t.points b := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(Finset.mem_filter.mp hw).2,hr _ w.property⟩
    · intro hz
      obtain ⟨w,hw,e⟩ := hon z hz
      exact ⟨⟨w,hw⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ hz.1⟩,e⟩
  rw [count,← he,hi.ncard_image,ncard_coe_finset,← Finset.sum_filter]
  simp [D]

end CFMPA.Sharp
