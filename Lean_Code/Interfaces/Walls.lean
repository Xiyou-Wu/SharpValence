import Lean_Code.Proofs.Local.Lift
import Lean_Code.Foundations.Descent.TileFinite

/-! R2 §12. Identification of individual wall planes by a homeomorphism
of wall regions preserving the boundary as a set. No wall labelling is
assumed to be preserved. -/
noncomputable section
namespace CFMPA.Review.Walls
open CFMPA.Kojima CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set
open scoped Classical
variable {W U : Type} {n : W → V4} {m : U → V4}

theorem locallyFinite (hn : WallNormals n) : LocallyFinite (fun i => plane (n i)) := by
  intro x
  let s := {y : H | y.val 0 < x.val 0 + 1}
  have co : Continuous (fun y : H => y.val 0) := (continuous_apply _).comp continuous_subtype_val
  have hs : s ∈ 𝓝 x := (co.tendsto x).eventually (eventually_lt_nhds (by linarith))
  obtain ⟨S,hS⟩ := hn.time_finite (x.val 0 + 1)
  refine ⟨s,hs,S.finite_toSet.subset ?_⟩
  rintro i ⟨y,hy,hy'⟩
  apply hS
  have H := wall_time_bound y (hn.1 i) (D := 0)
    (by rw [lorentz_swap, show lorentz y.val (n i) = 0 from hy]; simp)
  simp only [mul_zero,zero_add,mul_one] at H
  exact H.trans (le_of_lt hy')

theorem closed (v : V4) : IsClosed (plane v) :=
  isClosed_eq (continuous_wall _) continuous_const

theorem connected {v : V4} (hv : lorentz v v = 1) : IsPreconnected (plane v) := by
  let a : Bool → V4 := fun b => if b then v else -v
  have eq : plane v = wallRegion a := by
    ext x
    have H : lorentz x.val (-v) = -lorentz x.val v := by
      unfold lorentz
      simp only [Pi.neg_apply]
      ring
    simp [plane,wallRegion,a,Bool.forall_bool,H]
    constructor
    · intro h; simp [h]
    · exact fun h => le_antisymm h.2 h.1
  obtain ⟨x,hx⟩ := plane_point hv
  rw [eq] at hx ⊢
  letI : PathConnectedSpace (wallRegion a) := connected_wall ⟨x,hx⟩
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

theorem unique (hn : WallNormals n) {i j : W} {x : H}
    (hi : x ∈ plane (n i)) (hj : x ∈ plane (n j)) : i = j :=
  Classical.byContradiction fun ne => Set.disjoint_left.mp (hn.boundary.1 ne) hi hj

theorem one_plane (hn : WallNormals n) {D : Set H} (hd : IsPreconnected D)
    (sub : D ⊆ frontier (wallRegion n)) (ne : D.Nonempty) : ∃ i, D ⊆ plane (n i) := by
  rw [hn.frontier] at sub
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
  let rest := ⋃ j : {j // i ≠ j}, plane (n j.val)
  have hc : IsClosed rest :=
    ((locallyFinite hn).comp_injective Subtype.val_injective).isClosed_iUnion (fun _ => closed _)
  have cov : D ⊆ plane (n i) ∪ rest := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (sub hy)
    by_cases h : i = j
    · exact .inl (h.symm ▸ hj)
    exact .inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  refine ⟨i,fun y hy => ?_⟩
  by_contra he
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp hd _ _ (closed _) hc cov
    ⟨x,hx,hi⟩ ⟨y,hy,(cov hy).resolve_left he⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
  exact j.property (unique hn hz hj)

theorem maps (hn : WallNormals n) (hm : WallNormals m) (g : wallRegion n ≃ₜ wallRegion m)
    (bd : ∀ x : wallRegion n, x.val ∈ frontier (wallRegion n) →
      (g x).val ∈ frontier (wallRegion m)) (i : W) :
    ∃ j, ∀ x : wallRegion n, x.val ∈ plane (n i) → (g x).val ∈ plane (m j) := by
  let a : plane (n i) → wallRegion n := fun x => ⟨x.val,hn.boundary.2 i x.property⟩
  let f : plane (n i) → H := fun x => (g (a x)).val
  have ca : Continuous a := continuous_subtype_val.subtype_mk _
  have cf : Continuous f := (g.continuous.comp ca).subtype_val
  letI : PreconnectedSpace (plane (n i)) :=
    isPreconnected_iff_preconnectedSpace.mp (connected (hn.1 _))
  obtain ⟨x,hx⟩ := plane_point (hn.1 i)
  have sub : range f ⊆ frontier (wallRegion m) := by
    rintro _ ⟨z,rfl⟩
    exact bd _ (by rw [hn.frontier]; exact mem_iUnion.mpr ⟨i,z.property⟩)
  obtain ⟨j,hj⟩ := one_plane hm (isPreconnected_range cf) sub ⟨_,⟨⟨x,hx⟩,rfl⟩⟩
  exact ⟨j,fun y hy => hj ⟨⟨y.val,hy⟩,rfl⟩⟩

theorem permute (hn : WallNormals n) (hm : WallNormals m) (g : wallRegion n ≃ₜ wallRegion m)
    (bd : ∀ x : wallRegion n, x.val ∈ frontier (wallRegion n) ↔
      (g x).val ∈ frontier (wallRegion m)) :
    ∃ q : W ≃ U, ∀ i (x : wallRegion n), x.val ∈ plane (n i) ↔
      (g x).val ∈ plane (m (q i)) := by
  choose q hq using maps hn hm g (fun x => (bd x).mp)
  choose r hr using maps hm hn g.symm (fun y hy =>
    (bd _).mpr (by rw [g.apply_symm_apply]; exact hy))
  have left (i) : r (q i) = i := by
    obtain ⟨x,hx⟩ := plane_point (hn.1 i)
    let z : wallRegion n := ⟨x,hn.boundary.2 _ hx⟩
    have h := hr (q i) _ (hq i z hx)
    rw [g.symm_apply_apply] at h
    exact unique hn h hx
  have right (j) : q (r j) = j := by
    obtain ⟨x,hx⟩ := plane_point (hm.1 j)
    let z : wallRegion m := ⟨x,hm.boundary.2 _ hx⟩
    have h := hq (r j) _ (hr j z hx)
    rw [g.apply_symm_apply] at h
    exact unique hm h hx
  refine ⟨⟨q,r,left,right⟩,fun i x => ⟨hq i x,fun h => ?_⟩⟩
  have H := hr (q i) (g x) h
  rwa [g.symm_apply_apply,left] at H

end CFMPA.Review.Walls
#print axioms CFMPA.Review.Walls.permute
