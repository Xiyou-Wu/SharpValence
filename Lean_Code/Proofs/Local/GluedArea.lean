import Lean_Code.Proofs.Sharp.Model
import Lean_Code.Proofs.Local.OpenMeasure

/-! R2 Lemma 7.2. Gluing area on the quotient. Compact induction patches
finite Borel measures using the compatibility of the lifts of a sheet. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane MeasureTheory Set Topology Filter
open scoped Classical

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (p : XY → Y)

def EqualArea : Prop :=
  ∀ {u v : Set XY}, MeasurableSet u → MeasurableSet v →
    (∀ z ∈ u, 0 < z.2) → (∀ z ∈ v, 0 < z.2) → InjOn p u → InjOn p v →
    p '' u = p '' v → hyperbolic u = hyperbolic v

def Patch (s : Set Y) : Prop :=
  ∃ (V : Set Y) (μ : Measure Y), s ⊆ V ∧ IsOpen V ∧ IsFiniteMeasure μ ∧
    ∀ (u : Set XY), IsOpen u → (∀ z ∈ u, 0 < z.2) → InjOn p u →
    ∀ t ⊆ V, t ⊆ p '' u → MeasurableSet t → μ t = hyperbolic (p ⁻¹' t ∩ u)

theorem Patch.union (hl : IsLocalHomeomorphOn p {z | 0 < z.2}) {s t : Set Y} (hs : Patch p s) (ht : Patch p t) : Patch p (s ∪ t) := by
  obtain ⟨U,μ,hs,hu,fin,hμ⟩ := hs
  obtain ⟨V,ν,ht,hv,fin',hν⟩ := ht
  refine ⟨U ∪ V,μ.restrict Vᶜ + ν.restrict V,union_subset_union hs ht,hu.union hv,
    inferInstance,?_⟩
  intro u ho hp hi t htu hts hm
  rw [Measure.add_apply, Measure.restrict_apply hm, Measure.restrict_apply hm,
    hμ u ho hp hi _ (by grind) (inter_subset_left.trans hts)
      (hm.inter hv.measurableSet.compl),
    hν u ho hp hi _ inter_subset_right (inter_subset_left.trans hts)
      (hm.inter hv.measurableSet)]
  let A := p ⁻¹' (t ∩ Vᶜ) ∩ u
  let B := p ⁻¹' (t ∩ V) ∩ u
  have H : A ∪ B = p ⁻¹' t ∩ u := by ext; simp [A,B]; tauto
  have D : Disjoint A B := by rw [disjoint_left]; simp [A,B]; grind
  have hb : MeasurableSet B := by
    have hc : ContinuousOn p u := hl.continuousOn.mono (fun x hx => hp x hx)
    have h := hc.measurable_piecewise (g := fun _ => p 0) continuousOn_const ho.measurableSet
    convert (h (hm.inter hv.measurableSet)).inter ho.measurableSet using 1
    ext x; by_cases hx : x ∈ u <;> simp [B,hx]
  exact (measure_union D hb).symm.trans (congrArg hyperbolic H)

private theorem measurable_pull {u : Set XY} {t : Set Y} (ho : IsOpen u)
    (hc : ContinuousOn p u) (hm : MeasurableSet t) : MeasurableSet (p ⁻¹' t ∩ u) := by
  have h := hc.measurable_piecewise (g := fun _ => p 0) continuousOn_const ho.measurableSet
  convert (h hm).inter ho.measurableSet using 1
  ext x; by_cases hx : x ∈ u <;> simp [hx]

private theorem hyperbolic_finite {K : Set XY} (hc : IsCompact K) (hp : ∀ x ∈ K, 0 < x.2) :
    hyperbolic K < ⊤ := by
  have hi : IntegrableOn density K :=
    ContinuousOn.integrableOn_compact hc
      (continuousOn_const.div (continuous_snd.pow 2).continuousOn
        fun p hp' => pow_ne_zero _ (hp p hp').ne')
  rw [hyperbolic,withDensity_apply']
  exact hi.lintegral_lt_top

theorem gluing (hp : IsLocalHomeomorphOn p {z | 0 < z.2}) (he : EqualArea p)
    (hs : ∀ y, ∃ z : H, p z.val = y) (hc : IsCompact (univ : Set Y)) :
    Patch p univ := by
  refine hc.induction_on ?_ ?_ ?_ ?_
  · refine ⟨∅,0,Subset.rfl,isOpen_empty,inferInstance,?_⟩
    intro u _ _ _ t ht _ _
    simp [subset_empty_iff.mp ht]
  · rintro a b hab ⟨V,μ,hb,h⟩
    exact ⟨V,μ,hab.trans hb,h⟩
  · intro s t a b; exact Patch.union p hp a b
  intro y _
  obtain ⟨z,rfl⟩ := hs y
  obtain ⟨e,he',ee⟩ := hp z.val z.property
  obtain ⟨K,hK,hz,hsub⟩ := exists_compact_subset
    (e.open_source.inter (isOpen_lt continuous_const continuous_snd)) ⟨he',z.property⟩
  let u := interior K
  have hu : IsOpen u := isOpen_interior
  have up : ∀ x ∈ u, 0 < x.2 := fun _ hx => (hsub (interior_subset hx)).2
  have hi : InjOn p u := by rw [ee]; exact e.injOn.mono (interior_subset.trans (hsub.trans inter_subset_left))
  have ho : IsOpen (p '' u) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    exact CFMPA.Sharp.open_projection hp x (up _ hx) u (hu.mem_nhds hx)
  have hc' : ContinuousOn p u := hp.continuousOn.mono (fun x hx => up x hx)
  haveI : IsFiniteMeasure (hyperbolic.restrict u) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (hyperbolic_finite hK (fun x hx => (hsub hx).2)).ne (measure_mono interior_subset))
  refine ⟨p '' u,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨_,hz,rfl⟩),
    p '' u,(hyperbolic.restrict u).map p,Subset.rfl,ho,inferInstance,?_⟩
  intro v hv vp iv t ht htv hm
  rw [Measure.map_apply_of_aemeasurable (hc'.aemeasurable hu.measurableSet) hm,
    Measure.restrict_apply' hu.measurableSet]
  apply he (measurable_pull p hu hc' hm)
    (measurable_pull p hv (hp.continuousOn.mono (fun x hx => vp x hx)) hm)
    (fun x hx => up x hx.2) (fun x hx => vp x hx.2)
    (hi.mono inter_subset_right) (iv.mono inter_subset_right)
  have H (w : Set XY) (hw : t ⊆ p '' w) : p '' (p ⁻¹' t ∩ w) = t := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_left) ?_
    intro x hx
    obtain ⟨u,hu,rfl⟩ := hw hx
    exact ⟨u,⟨hx,hu⟩,rfl⟩
  exact (H u ht).trans (H v htv).symm

end CFMPA.Dir
