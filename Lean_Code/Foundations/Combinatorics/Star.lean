import Mathlib.Topology.Covering.Basic

/-! R1 lines 632–636. Glue inverse maps on the intersections of the closed
small simplices with an open star. Closedness is relative to that star. -/
namespace CFMP7.Combinatorics
open Set Function

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The patch maps may be extended arbitrarily off their closed cells.
They are required to be actual inverses only there. -/
structure Patches (p : E → X) (V : Set X) (U : Set E) where
  n : ℕ
  cell : Fin n → Set V
  closed : ∀ i, IsClosed (cell i)
  covers : ∀ x : V, ∃ i, x ∈ cell i
  lift : Fin n → V → E
  cont : ∀ i, ContinuousOn (lift i) (cell i)
  inside : ∀ i x, x ∈ cell i → lift i x ∈ U
  right : ∀ i x, x ∈ cell i → p (lift i x) = x
  left : ∀ i x, x ∈ cell i → ∀ e ∈ U, p e = x → lift i x = e

namespace Patches
variable {p : E → X} {V : Set X} {U : Set E}
variable (s : Patches p V U)

theorem agree (x : V) {i j : Fin s.n} (hi : x ∈ s.cell i) (hj : x ∈ s.cell j) :
    s.lift i x = s.lift j x :=
  s.left i x hi _ (s.inside j x hj) (s.right j x hj)

/-- In particular, if both flags restrict to the same minimal subflag,
their values agree at every overlap. No ambient closedness is required. -/
theorem inverse_exists (s : Patches p V U) :
    ∃ g : V → E, Continuous g ∧ (∀ x, g x ∈ U) ∧ (∀ x, p (g x) = x) ∧
      ∀ x : V, ∀ e ∈ U, p e = x → g x = e := by
  classical
  choose i hi using s.covers
  let g : V → E := fun x => s.lift (i x) x
  have hc (j : Fin s.n) : ContinuousOn g (s.cell j) :=
    (s.cont j).congr (fun x hx => s.agree x (hi x) hx)
  refine ⟨g, ?_, fun x => s.inside _ _ (hi x), fun x => s.right _ _ (hi x),
    fun x => s.left _ _ (hi x)⟩
  apply continuous_iff_isClosed.mpr
  intro t ht
  have eq : g ⁻¹' t = ⋃ j, (s.cell j ∩ g ⁻¹' t) := by
    ext x
    exact ⟨fun h => mem_iUnion.mpr ⟨i x, hi x, h⟩,
      fun h => (mem_iUnion.mp h).choose_spec.2⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun j =>
    (hc j).preimage_isClosed_of_isClosed (s.closed j) ht

theorem inj (s : Patches p V U) (maps : MapsTo p U V) : InjOn p U := by
  intro a ha b hb eq
  let x : V := ⟨p b, maps hb⟩
  obtain ⟨i,hi⟩ := s.covers x
  exact (s.left i x hi a ha eq).symm.trans (s.left i x hi b hb rfl)

theorem surj (s : Patches p V U) : SurjOn p U V := by
  intro x hx
  obtain ⟨i,hi⟩ := s.covers ⟨x,hx⟩
  exact ⟨_,s.inside i _ hi,s.right i _ hi⟩

theorem detects_open (s : Patches p V U) (hp : Continuous p)
    (hv : IsOpen V) (hu : IsOpen U) {W : Set X} (hw : W ⊆ V) :
    IsOpen W ↔ IsOpen (p ⁻¹' W ∩ U) := by
  refine ⟨fun h => (h.preimage hp).inter hu, fun h => ?_⟩
  obtain ⟨g,hg,hgu,hpg,_⟩ := s.inverse_exists
  have e : W = Subtype.val '' (g ⁻¹' (p ⁻¹' W ∩ U)) := by
    ext x
    constructor
    · intro hx
      let v : V := ⟨x,hw hx⟩
      exact ⟨v, ⟨show p (g v) ∈ W by rw [hpg]; exact hx, hgu v⟩, rfl⟩
    · rintro ⟨v,hv,rfl⟩
      rw [← hpg v]
      exact hv.1
  rw [e]
  exact hv.isOpenMap_subtype_val _ (h.preimage hg)

end Patches

/-- Distinct lifts of the center index disjoint open sheets. There is no
finiteness requirement on the number of sheets. -/
structure Star (p : E → X) (x : X) where
  I : Type
  first : I
  V : Set X
  center : x ∈ V
  base_open : IsOpen V
  U : I → Set E
  sheet_open : ∀ i, IsOpen (U i)
  maps : ∀ i, MapsTo p (U i) V
  disjoint : Pairwise (Disjoint on U)
  all_lifts : p ⁻¹' V ⊆ ⋃ i, U i
  patches : ∀ i, Patches p V (U i)

theorem Star.even {p : E → X} {x : X} (s : Star p x) (hp : Continuous p) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  letI : TopologicalSpace s.I := ⊥
  letI : DiscreteTopology s.I := ⟨rfl⟩
  letI : Nonempty s.I := ⟨s.first⟩
  obtain ⟨e,_,_⟩ := (s.patches s.first).surj s.center
  letI : Nonempty (X → E) := ⟨fun _ => e⟩
  let tr := IsOpen.trivializationDiscrete (f := p) s.U s.V s.base_open
    (fun i _ hw => (s.patches i).detects_open hp s.base_open (s.sheet_open i) hw)
    (fun i => (s.patches i).inj (s.maps i)) (fun i => (s.patches i).surj)
    s.disjoint s.all_lifts
  have h : x ∈ tr.baseSet := s.center
  exact (IsEvenlyCovered.of_trivialization (t := tr) h).to_isEvenlyCovered_preimage

theorem Star.covering {p : E → X} (hp : Continuous p) (s : ∀ x, Star p x) :
    IsCoveringMap p ∧ Surjective p := by
  refine ⟨fun x => (s x).even hp, fun x => ?_⟩
  obtain ⟨e,_,he⟩ := ((s x).patches (s x).first).surj (s x).center
  exact ⟨e,he⟩

end CFMP7.Combinatorics

