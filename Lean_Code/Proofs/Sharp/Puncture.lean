import Lean_Code.Proofs.Sharp.Regular

/-! R2 Lemma 7.2. Isolated exceptional vertices are removable for
openness of a finite-to-one map of surfaces. -/
noncomputable section
namespace CFMPA.Sharp
open Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [T2Space Y]

def Punctured (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V \ {y})

theorem open_remove_vertices (f : X → Y) (hc : Continuous f)
    (hx : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ z ∈ U, z ≠ x)
    (hy : Punctured Y) (hf : ∀ y, (f ⁻¹' {y}).Finite)
    {B : Set Y} (hb : B.Finite)
    (ho : ∀ x, f x ∉ B → ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x)) :
    IsOpenMap f := by
  intro U hu
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hxU,rfl⟩
  let K := (f ⁻¹' {f x}) \ {x}
  have hk : IsClosed K := ((hf (f x)).diff).isClosed
  have hxk : x ∉ K := fun h => h.2 rfl
  obtain ⟨V,hv,hxv,hV⟩ := normal_exists_closure_subset (isClosed_singleton (X := X) (x := x))
    (hu.inter hk.isOpen_compl) (singleton_subset_iff.mpr ⟨hxU,hxk⟩)
  have he (z) (hz : z ∈ closure V) (eq : f z = f x) : z = x := by
    by_contra hn
    exact (hV hz).2 ⟨eq,hn⟩
  have hm : x ∈ V := hxv rfl
  have ha : f x ∉ f '' frontier V := by
    rintro ⟨z,hz,eq⟩
    exact hz.2 (hv.interior_eq.symm ▸ ((he z hz.1 eq).symm ▸ hm))
  have hA : (f '' frontier V)ᶜ ∩ (B \ {f x})ᶜ ∈ 𝓝 (f x) :=
    inter_mem ((hc.isClosedMap _ isClosed_frontier).isOpen_compl.mem_nhds ha)
      ((hb.diff (t := {f x})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
  obtain ⟨W,hw,hW,hp⟩ := hy (f x) _ hA
  have hreg (y) (h : y ∈ W \ {f x}) : y ∉ B :=
    fun hy => (hW h.1).2 ⟨hy,h.2⟩
  have hi (z) (hz : z ∈ V) (h : f z ∈ W \ {f x}) : f z ∈ interior (f '' V) :=
    mem_interior_iff_mem_nhds.mpr (ho z (hreg _ h) _ (hv.mem_nhds hz))
  have hn : ((W \ {f x}) ∩ interior (f '' V)).Nonempty := by
    obtain ⟨z,⟨hz,hfz⟩,hne⟩ := hx x _ (inter_mem (hv.mem_nhds hm) (hc.continuousAt hw))
    have h : f z ∈ W \ {f x} := ⟨hfz,fun h => hne (he z (subset_closure hz) h)⟩
    exact ⟨_,h,hi z hz h⟩
  have hh : W \ {f x} ⊆ interior (f '' V) := by
    refine hp.subset_of_closure_inter_subset isOpen_interior hn ?_
    rintro y ⟨h,h'⟩
    have H := closure_minimal (interior_subset.trans (image_mono (subset_closure (s := V))
      (f := f))) (hc.isClosedMap _ isClosed_closure) h
    obtain ⟨z,hz,rfl⟩ := H
    refine hi z ?_ h'
    by_contra hn
    exact (hW h'.1).1 ⟨z,⟨hz,fun hi => hn (interior_subset hi)⟩,rfl⟩
  refine mem_of_superset hw fun y hy => ?_
  by_cases h : y = f x
  · exact ⟨x,hxU,h.symm⟩
  obtain ⟨z,hz,eq⟩ := interior_subset (hh ⟨hy,h⟩)
  exact ⟨z,(hV (subset_closure hz)).1,eq⟩

end CFMPA.Sharp
