import Lean_Code.Proofs.Sharp.Homeo

/-! R2 Lemma 7.2. Two charts meeting along a projected side must fill
a neighborhood once their interior sheets have disjoint images. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped Classical

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]

def ExteriorConnected (A : Set E) (x : E) :=
  ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V \ A)

/-- A local statement on one side of the separating curve. -/
theorem fill_side {A B : Set E} {x : E} (hA : IsClosed A) (ha : ExteriorConnected A x)
    (e : OpenPartialHomeomorph E E) (he : x ∈ e.source)
    (hb : e x ∈ closure (interior B))
    (hmatch : ∀ᶠ z in 𝓝 x, z ∈ frontier A ↔ e z ∈ frontier B)
    (hdis : ∀ᶠ z in 𝓝 x, z ∈ interior A → e z ∉ interior B) :
    ∀ᶠ z in 𝓝 x, z ∈ A ∨ e z ∈ B := by
  obtain ⟨V,hv,hV,hc⟩ := ha _ (inter_mem (e.open_source.mem_nhds he) (inter_mem hmatch hdis))
  let W := interior (e ⁻¹' interior B)
  have hopen (z) (hz : z ∈ V) (hb : e z ∈ interior B) : z ∈ W :=
    mem_interior_iff_mem_nhds.mpr ((e.continuousAt (hV hz).1) (isOpen_interior.mem_nhds hb))
  have hm : ((V \ A) ∩ W).Nonempty := by
    have H := e.image_mem_nhds he hv
    obtain ⟨b,⟨z,hz,rfl⟩,hbi⟩ := mem_closure_iff_nhds.mp hb _ H
    refine ⟨z,⟨hz,?_⟩,hopen z hz hbi⟩
    intro h
    have hi : z ∉ interior A := fun ha => (hV hz).2.2 ha hbi
    exact ((hV hz).2.1.mp ⟨subset_closure h,hi⟩).2 hbi
  have H : V \ A ⊆ W := by
    apply hc.subset_of_closure_inter_subset isOpen_interior hm
    rintro z ⟨hz,hv,hn⟩
    have h : e z ∈ closure (interior B) := by
      apply mem_closure_iff_nhds.mpr
      intro U hu
      obtain ⟨u,hU,hw⟩ := mem_closure_iff_nhds.mp hz _ ((e.continuousAt (hV hv).1) hu)
      exact ⟨e u,hU,interior_subset (s := e ⁻¹' interior B) hw⟩
    apply hopen z hv
    by_contra hb
    exact hn (hA.frontier_subset ((hV hv).2.1.mpr ⟨closure_mono interior_subset h,hb⟩))
  filter_upwards [hv] with z hz
  exact or_iff_not_imp_left.mpr fun hn => interior_subset
    (show e z ∈ interior B from interior_subset (s := e ⁻¹' interior B) (H ⟨hz,hn⟩))

end CFMPA.Sharp
