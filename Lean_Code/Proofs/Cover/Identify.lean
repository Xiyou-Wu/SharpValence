import Lean_Code.Proofs.Cover.Universal
import Lean_Code.Proofs.Cover.WallPanel

/-! R2 §3. Uniqueness of identification with any universal cover,
specified by one lifted labeled tetrahedron. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Combinatorics CFMP7.Realization CFMP7.Spec
open Set Function Truncated Layers Topology Filter CFMP7.Kernel
open scoped Classical

private theorem local_paths {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocPathConnectedSpace Y] {p : X → Y} (h : IsCoveringMap p) : LocPathConnectedSpace X := by
  refine locPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr fun x u hu hx => ?_
  obtain ⟨e,he,_⟩ := h.isLocalHomeomorph x
  letI : LocPathConnectedSpace e.source := e.isOpenEmbedding_restrict.locPathConnectedSpace
  let a : e.source := ⟨x,he⟩
  let V : Set e.source := Subtype.val ⁻¹' u
  have ha : a ∈ V := hx
  have ho : IsOpen V := hu.preimage continuous_subtype_val
  have hp := (isPathConnected_pathComponentIn ha).image continuous_subtype_val
  have hm : x ∈ Subtype.val '' pathComponentIn V a := ⟨a,mem_pathComponentIn_self ha,rfl⟩
  exact mem_of_superset ((e.open_source.isOpenMap_subtype_val _ (ho.pathComponentIn a)).mem_nhds hm)
    (hp.subset_pathComponentIn hm (image_subset_iff.mpr pathComponentIn_subset))

variable {T : Type} [Fintype T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A)) (s : Series A)

include r in
theorem locally_path_connected : LocPathConnectedSpace ↥(K s) := by
  letI : LocPathConnectedSpace Model := Convex.locPathConnectedSpace _
    CFMPA.Family.Weak.Model.convex_block
  let f (z : Σ _ : Tile s, Model) := chart r s z.1 z.2
  have h : IsQuotientMap f := by
    refine isQuotientMap_iff.mpr ⟨fun x => ?_,fun U => ?_⟩
    · obtain ⟨b,y,he⟩ := chart_surj r s x
      exact ⟨⟨b,y⟩,he⟩
    rw [isOpen_sigma_iff]
    exact chart_open r s U
  exact h.locPathConnectedSpace

variable [PreconnectedSpace (FixedCore P)] (hf : NoFlip P)
  {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] {q : Y → FixedCore P}

theorem identify_point (hq : IsCoveringMap q) (x : ↥(K s)) (y : Y)
    (h : q y = (atlas r s hf).p x) :
    ∃! e : ↥(K s) ≃ₜ Y, e x = y ∧ ∀ z, q (e z) = (atlas r s hf).p z := by
  obtain ⟨hs,hp,onto,_⟩ := universal r s hf
  letI := hs
  letI := locally_path_connected r s
  letI := (hp.isQuotientMap onto).locPathConnectedSpace
  letI := local_paths hq
  obtain ⟨f,⟨fx,eq⟩,_⟩ := hq.existsUnique_continuousMap_lifts ⟨_,hp.continuous⟩ x y h
  obtain ⟨g,⟨gy,eq'⟩,_⟩ := hp.existsUnique_continuousMap_lifts ⟨_,hq.continuous⟩ y x h.symm
  have ef (z) : q (f z) = (atlas r s hf).p z := congrFun eq z
  have eg (z) : (atlas r s hf).p (g z) = q z := congrFun eq' z
  have left : LeftInverse g f := congrFun (hp.eq_of_comp_eq
    (g.continuous.comp f.continuous) continuous_id (funext fun z => (eg _).trans (ef _))
    x (by simp [fx,gy]))
  have right : RightInverse g f := congrFun (hq.eq_of_comp_eq
    (f.continuous.comp g.continuous) continuous_id (funext fun z => (ef _).trans (eg _))
    y (by simp [fx,gy]))
  refine ⟨⟨⟨f,g,left,right⟩,f.continuous,g.continuous⟩,⟨fx,ef⟩,fun e he => ?_⟩
  exact Homeomorph.ext (congrFun (hq.eq_of_comp_eq e.continuous f.continuous
    (funext fun z => (he.2 z).trans (ef z).symm) x (he.1.trans fx.symm)))

theorem identify (hq : IsCoveringMap q) (b : Tile s) (F : Model → Y) (hF : Continuous F)
    (proj : ∀ u, q (F u) = base P (label s b) u) :
    ∃! e : ↥(K s) ≃ₜ Y, (∀ u, e (chart r s b u) = F u) ∧
      ∀ z, q (e z) = (atlas r s hf).p z := by
  letI : PreconnectedSpace Model := isPreconnected_iff_preconnectedSpace.mp
    CFMPA.Family.Weak.Model.convex_block.isPreconnected
  have h (u) : q (F u) = (atlas r s hf).p (chart r s b u) :=
    (proj u).trans ((atlas r s hf).project b u).symm
  obtain ⟨e,⟨he,hp⟩,uniq⟩ :=
    identify_point r s hf hq (chart r s b center) (F center) (h center)
  exact ⟨e,⟨congrFun (hq.eq_of_comp_eq (e.continuous.comp (chart_cont r s b)) hF
    (funext fun u => (hp _).trans (h u).symm) center he),hp⟩,
    fun f hf => uniq f ⟨hf.1 center,hf.2⟩⟩

end CFMPA.Cover.Charts

