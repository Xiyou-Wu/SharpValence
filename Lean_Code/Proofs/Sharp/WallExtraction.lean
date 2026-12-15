import Lean_Code.Proofs.Descent.FullWalls
import Lean_Code.Proofs.Hessian.Support
import Lean_Code.Proofs.Global.HalfUnique

/-! A connected closed sheet with boundary locally cut out by a single
hyperbolic halfspace is exactly the intersection of its supporting
halfspaces. No completeness or local finiteness of the planes is assumed. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Descent.FullWalls

def HalfAt (C B : Set H) (n : V4) (x : H) :=
  ∀ᶠ u in 𝓝 x, (u ∈ C ↔ lorentz u.val n ≤ 0) ∧ (u ∈ B ↔ u ∈ plane n)

structure Region (C B : Set H) : Prop where
  conn : IsConnected C
  closed : IsClosed C
  bdClosed : IsClosed B
  sub : B ⊆ C
  inside : ∀ x ∈ C, x ∉ B → C ∈ 𝓝 x
  wall : ∀ x ∈ B, ∃ n : V4, lorentz n n = 1 ∧ HalfAt C B n x

private theorem propagate {S T : Set H} (hc : IsPreconnected S)
    (hn : (S ∩ T).Nonempty)
    (yes : ∀ x ∈ S, x ∈ T → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T)
    (no : ∀ x ∈ S, x ∉ T → ∀ᶠ y in 𝓝 x, y ∈ S → y ∉ T) : S ⊆ T := by
  let U := interior {y | y ∈ S → y ∈ T}
  let V := interior {y | y ∈ S → y ∉ T}
  have hu (x) (hx : x ∈ S) (ht : x ∈ T) : x ∈ U :=
    mem_interior_iff_mem_nhds.mpr (yes x hx ht)
  have hv (x) (hx : x ∈ S) (ht : x ∉ T) : x ∈ V :=
    mem_interior_iff_mem_nhds.mpr (no x hx ht)
  have h : S ⊆ U ∪ V := fun x hx => (em (x ∈ T)).imp (hu _ hx) (hv _ hx)
  obtain ⟨z,hz,hz'⟩ := hn
  intro x hx
  by_contra ht
  obtain ⟨w,hw,hw₁,hw₂⟩ := hc U V isOpen_interior isOpen_interior h
    ⟨z,hz,hu _ hz hz'⟩ ⟨x,hx,hv _ hx ht⟩
  exact interior_subset hw₂ hw (interior_subset hw₁ hw)

def Active (C B : Set H) (n : V4) : Prop :=
  lorentz n n = 1 ∧ ∃ x ∈ B, HalfAt C B n x

namespace Region
variable {C B : Set H} (R : Region C B)
include R

theorem full {n : V4} (hn : Active C B n) :
    ∀ x ∈ plane n, x ∈ B ∧ HalfAt C B n x := by
  obtain ⟨z,hz,h⟩ := hn.2
  have hz' := h.self_of_nhds.2.mp hz
  have hl : LocalPlanes B := by
    intro x hx
    obtain ⟨m,hm,he⟩ := R.wall _ hx
    exact ⟨m,hm,he.mono fun _ hw => hw.2⟩
  have hs := extend R.bdClosed hl hn.1 hz' (h.mono fun _ hw => hw.2)
  have H : plane n ⊆ {x | HalfAt C B n x} := by
    apply propagate (CFMPA.Review.Walls.connected hn.1) ⟨z,hz',h⟩
    · intro x _ h
      exact (Filter.Eventually.eventually_nhds h).mono fun _ he _ => he
    intro x hx hh
    obtain ⟨m,hm,he⟩ := R.wall _ (hs hx)
    filter_upwards [Filter.Eventually.eventually_nhds he] with y hy hy' hn'
    have hmy := hy.self_of_nhds.2.mp (hs hy')
    have eq := half_unique hn.1 hm y hy' hmy (by
      filter_upwards [hn',hy] with u hu hv using hu.1.symm.trans hv.1)
    subst m
    exact hh he
  exact fun _ hx => ⟨hs hx,H hx⟩

theorem support {n : V4} (hn : Active C B n) :
    ∀ x ∈ C, lorentz x.val n ≤ 0 := by
  obtain ⟨z,hz,h⟩ := hn.2
  change C ⊆ {x | lorentz x.val n ≤ 0}
  refine propagate R.conn.2 ⟨z,R.sub hz,h.self_of_nhds.1.mp (R.sub hz)⟩ ?_ ?_
  · intro x _ hx
    rcases (show lorentz x.val n ≤ 0 from hx).eq_or_lt with he|hl
    · exact (R.full hn x he).2.mono fun _ hy => hy.1.mp
    exact (((continuous_wall n).tendsto x).eventually (eventually_lt_nhds hl)).mono
      fun _ hy _ => hy.le
  intro x _ hx
  have hh : 0 < lorentz x.val n := lt_of_not_ge hx
  exact (((continuous_wall n).tendsto x).eventually (eventually_gt_nhds hh)).mono
    fun _ hy _ => hy.not_ge

theorem extract :
    ∃ (I : Type) (n : I → V4), WallNormals n ∧ C = wallRegion n ∧
      ∀ x, x ∈ B ↔ ∃ i, x ∈ plane (n i) := by
  let I := {n // Active C B n}
  let n : I → V4 := Subtype.val
  have sub : C ⊆ wallRegion n := fun _ hx i => R.support i.property _ hx
  have inc (i : I) : plane (n i) ⊆ B := fun _ hx => (R.full i.property _ hx).1
  have dis : Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j))) := by
    intro i j ne
    apply disjoint_left.mpr
    intro z hz hw
    exact ne (Subtype.ext (half_unique i.property.1 j.property.1 z hz hw (by
      filter_upwards [(R.full i.property _ hz).2,(R.full j.property _ hw).2] with u hu hv
        using hu.1.symm.trans hv.1)))
  refine ⟨I,n,supports n (fun i => i.property.1) dis (fun i => (inc i).trans (R.sub.trans sub)),
    Set.Subset.antisymm sub ?_,?_⟩
  · obtain ⟨z,hz⟩ := R.conn.1
    letI := CFMPA.Kojima.connected_wall (n:=n) ⟨z,sub hz⟩
    refine propagate (isPreconnected_iff_preconnectedSpace.mpr inferInstance)
      ⟨z,sub hz,hz⟩ ?_ ?_
    · intro x _ hx
      by_cases h : x ∈ B
      · obtain ⟨m,hm,he⟩ := R.wall _ h
        exact he.mono fun _ hu hw => hu.1.mpr (hw ⟨m,hm,x,h,he⟩)
      exact (show ∀ᶠ y in 𝓝 x, y ∈ C from R.inside _ hx h).mono fun _ hy _ => hy
    intro x _ h
    exact (R.closed.isOpen_compl.eventually_mem h).mono fun _ hy _ => hy
  intro x
  constructor
  · intro hx
    obtain ⟨m,hm,he⟩ := R.wall _ hx
    exact ⟨⟨m,hm,x,hx,he⟩,he.self_of_nhds.2.mp hx⟩
  rintro ⟨i,hi⟩
  exact inc i hi

end Region
end CFMPA.Development
