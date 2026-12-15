import Lean_Code.Proofs.Cover.Identify
import Lean_Code.Interfaces.Walls

/-! R2 §3. The cap at every coded vertex maps onto its whole plane.
The proof also gives the converse, including all wall labels. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open Set Function Topology
open scoped unitInterval Classical
variable {U W : Type} [Fintype U] {A : Flags.Pairing U} {n : W → V4}

theorem wall_contractible (x : wallRegion n) : ContractibleSpace (wallRegion n) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨x,⟨⟨⟨fun z => wallArc z.1 z.2 x,
    continuous_wallArc continuous_fst continuous_snd continuous_const⟩,?_,?_⟩⟩⟩
  · intro y; exact Subtype.ext (arc_zero _ _)
  intro y;exact Subtype.ext (arc_one _ _)

variable (s : Layers.Series A) (hn : WallNormals n)
    (e : ↥(K s) ≃ₜ wallRegion n)
    (bd : ∀ x : ↥(K s), x.val ∈ boundary s ↔ (e x).val ∈ frontier (wallRegion n))

include hn bd in
theorem cap_plane (v : ↥(vertices s)) :
    ∃ i, ∀ x : ↥(K s), x.val v.val = 2/3 ↔ (e x).val ∈ plane (n i) := by
  obtain ⟨x,hx⟩ := (cap_nonempty s _).mpr v.property
  let c : ↥(boundary s) → ↥(K s) := fun z => ⟨z.val,z.property.1⟩
  let f : ↥(boundary s) → H := fun z => (e (c z)).val
  have hc : Continuous c := continuous_subtype_val.subtype_mk _
  have hf : Continuous f := (e.continuous.comp hc).subtype_val
  have hconn : IsPreconnected (cap s v.val) := by
    rw [←component s x hx];exact isPreconnected_connectedComponent
  have hfro : f '' cap s v.val ⊆ frontier (wallRegion n) := by
    rintro _ ⟨z,_,rfl⟩
    exact (bd _).mp z.property
  obtain ⟨i,hi⟩ := Review.Walls.one_plane hn (hconn.image f hf.continuousOn)
    hfro ⟨_,x,hx,rfl⟩
  let j : plane (n i) → wallRegion n := fun z => ⟨z.val,hn.boundary.2 i z.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have back (z : plane (n i)) : (e.symm (j z)).val ∈ boundary s := by
    rw [bd,e.apply_symm_apply,hn.frontier];exact mem_iUnion.mpr ⟨_,z.property⟩
  let g : plane (n i) → ↥(boundary s) := fun z => ⟨_,back z⟩
  have hg : Continuous g := (e.symm.continuous.comp hj).subtype_val.subtype_mk _
  letI : PreconnectedSpace (plane (n i)) := isPreconnected_iff_preconnectedSpace.mp
    (Review.Walls.connected (hn.1 _))
  have in_range : x ∈ range g := by
    refine ⟨⟨f x,hi ⟨x,hx,rfl⟩⟩,Subtype.ext ?_⟩
    exact congrArg (fun z : ↥(K s) => z.val) (e.symm_apply_apply (c x))
  have sub := (isPreconnected_range hg).subset_connectedComponent in_range
  rw [component s x hx] at sub
  refine ⟨i,fun y => ⟨fun hy => ?_,fun hy => ?_⟩⟩
  · exact hi ⟨⟨y.val,y.property,v.val,hy⟩,hy,rfl⟩
  have he : (e.symm (e y)).val v.val = 2/3 := sub ⟨⟨(e y).val,hy⟩,rfl⟩
  rwa [e.symm_apply_apply] at he

include hn bd in
theorem wall_labels :
    ∃! q : ↥(vertices s) ≃ W, ∀ v (x : ↥(K s)),
      x.val v.val = 2/3 ↔ (e x).val ∈ plane (n (q v)) := by
  choose q hq using cap_plane s hn e bd
  have inj : Injective q := by
    intro v w h
    apply Subtype.ext
    apply caps_inj s v.property
    ext x
    exact ((hq v ⟨x.val,x.property.1⟩).trans
      ((by rw [h] : (e ⟨x.val,x.property.1⟩).val ∈ plane (n (q v)) ↔
        (e ⟨x.val,x.property.1⟩).val ∈ plane (n (q w))).trans
        (hq w ⟨x.val,x.property.1⟩).symm))
  have sur : Surjective q := by
    intro i
    obtain ⟨x,hx⟩ := plane_point (hn.1 i)
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hn.boundary.2 i hx⟩
    have H : y.val ∈ boundary s := by
      rw [bd,hy,hn.frontier];exact mem_iUnion.mpr ⟨i,hx⟩
    obtain ⟨v,hv⟩ := H.2
    let a : ↥(vertices s) := ⟨v,(cap_nonempty s v).mp ⟨⟨y.val,H⟩,hv⟩⟩
    exact ⟨a,Review.Walls.unique hn ((hq a y).mp hv) (by rw [hy];exact hx)⟩
  refine ⟨Equiv.ofBijective q ⟨inj,sur⟩,hq,fun k hk => ?_⟩
  ext v
  obtain ⟨x,hx⟩ := (cap_nonempty s _).mpr v.property
  let y : ↥(K s) := ⟨x.val,x.property.1⟩
  exact Review.Walls.unique hn ((hk v y).mp hx) ((hq v y).mp hx)

end CFMPA.Cover.Truncated

