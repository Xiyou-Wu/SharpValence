import Lean_Code.Proofs.Cover.RawDraw

/-! R2 §4. Transfer of labels only: the projected edges remain the
original topological edges, not edges of the comparison tiling. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMPA.Cover.Truncated CFMP7 CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open CFMPA.Quant.Axis Set Function Topology Filter CFMP7.Realization CFMPA.Kojima
open scoped unitInterval Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {Q : Flags.Pairing (T × ℤˣ)}
    (w : Tower Q) (r : Relabel (Cover.Q P) (Glue.pairing Q))
    (M : MetricTarget P) (e : w.body ≃ₜ wallRegion M.n) (q : w.names ≃ M.I)
    (lift : ∀ b, M.Lift (Charts.label w.series b) (e ∘ Charts.chart r w.series b))
    (walls : ∀ i (x : w.body), x.val i.val = 2/3 ↔ (e x).val ∈ plane (M.n (q i)))

include lift in
theorem raw_bound : ∃ B, 1 ≤ B ∧ ∀ l x y, (w.labeling q).atRim l x y →
    ∀ z ∈ w.edgeSet q x y, ∀ z' ∈ w.edgeSet q x y, -lorentz (e z).val.val (e z').val.val ≤ B := by
  obtain ⟨D,hD,H⟩ := M.bounded_cells
  refine ⟨Real.cosh D,Real.one_le_cosh _,fun l x y hr => ?_⟩
  obtain ⟨b,hb⟩ := piece_of_edge hr
  rw [←Charts.code_range r] at hb
  have rep (z) (hz : z ∈ w.edgeSet q x y) :
      ∃ u, Charts.chart r w.series ⟨l,b⟩ u = z := by
    obtain ⟨u,hu⟩ := Charts.recover (Charts.code r b) (y := z.val)
      ⟨hz.1,fun i hi => hb (hz.2 i hi)⟩
    exact ⟨u,Subtype.ext hu⟩
  intro z hz z' hz'
  obtain ⟨u,rfl⟩ := rep z hz
  obtain ⟨v,rfl⟩ := rep z' hz'
  rw [← (hyp_distance _ _).2]
  exact Real.cosh_strictMonoOn.monotoneOn (hyp_distance _ _).1 hD.le
    (H _ _ (lift ⟨l,b⟩) u v)

include lift walls in
theorem marked_raw {J : Type} {t : J → Tile M.n}
    (ht : ∀ i, ∀ f, M.Lift i f → ∃ j, ∀ u k,
      (f u).val ∈ plane (M.n ((t j).label k)) ↔ row Kernel.standard u.val k = 0) :
    (w.labeling q).Marked t := by
  intro m c
  obtain ⟨j,hj⟩ := ht _ _ (lift ⟨m,c⟩)
  refine ⟨j,fun x hx => ?_⟩
  rw [←Layers.vert_range r c] at hx
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨k,hk⟩ := (by decide : ∀ i : Fin 4, ∃ k, i ≠ k) i
  obtain ⟨u,⟨hu,h0⟩,_⟩ := Family.Weak.Model.corner k i hk
  let z : Charts.Model := ⟨u,hu⟩
  refine ⟨i,Review.Walls.unique M.hn ((hj z i).mpr h0) ?_⟩
  apply (walls (w.name m (Layers.vert r c i)) _).mp
  change Charts.extend (Charts.code r c) z (Charts.code r c i) = 2/3
  rw [Charts.eval]
  exact (Family.Weak.Model.panel_coord u hu i).mp h0

variable [Nonempty T]

private theorem uniform_gap (A : T → Realization.Gram) :
    ∃ β : ℝ, 1 < β ∧ ∀ x i k, i ≠ k → β ≤ edge (A x) i k := by
  let Y := T × {z : Idx × Idx // z.1 ≠ z.2}
  let f (z : Y) := edge (A z.1) z.2.val.1 z.2.val.2
  let z : Y := ⟨Classical.ofNonempty,(0,1),by decide⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f ⟨z,Finset.mem_univ _⟩
  exact ⟨f i,edge_gt_one _ i.2.property,fun x j k ne =>
    hi ⟨x,(j,k),ne⟩ (Finset.mem_univ _)⟩

include lift walls in
theorem raw_setup (conn : Volume.FaceConnected P) (o : Review.NoReturn P) (sev : Seven P) :
    let a := (w.labeling q).code 0 (w.start.ang.side true)
    let b := (w.labeling q).code 0 (w.start.ang.side false)
    ∃ (J : Type) (t : J → Tile M.n) (B β : ℝ), 1 ≤ B ∧ 1 < β ∧
      w.Mounted q e t B ∧ Tiled t a b ∧
      ∀ j i k, i ≠ k → β ≤ edge (t j).A i k := by
  intro a b
  letI := M.metric
  obtain ⟨L,geo,hL,s,d,ht,lp,⟨_,_,ch,dx⟩,_,targets⟩ := turn_marking P conn o sev
  obtain ⟨F,hF,_,images⟩ := targets M
  let C := M.pull_metric ht dx ch lp s.ordinary F hF
  have mark : (w.labeling q).Marked C.tile := by
    apply marked_raw w r M e q lift walls
    intro i f hf
    obtain ⟨j,_,hj⟩ := (M.original_lifts F C images i).2 f hf
    exact ⟨j,hj⟩
  obtain ⟨B,hB,diam⟩ := raw_bound w r M e q lift
  obtain ⟨β,hβ,gap⟩ := uniform_gap (gramOf (edgeMap P) _ s.pos)
  refine ⟨_,C.tile,B,β,hB,hβ,⟨mark,walls,diam⟩,?_,fun j => gap j.base⟩
  have ho : ∀ j, Ordinary (C.tile j).A := fun j => C.ordinary j.base
  refine ⟨M.hn,ho,C.separate,fun j i =>
    ⟨_,_,C.shares j i,Descent.Development.opposite C.shares ho C.separate j i⟩,
    finite_shapes (gramOf (edgeMap P) _ s.pos) M.hn C.separate (fun j => ⟨j.base,rfl⟩),
    ((w.labeling q).code 0).injective.ne (w.start.ang.inj.ne (by decide)),?_⟩
  obtain ⟨c,hc,mem⟩ := w.start.order_block
  obtain ⟨j,hj⟩ := mark 0 ⟨c,hc⟩
  exact ⟨j,hj _ (mem 1),hj _ (mem 0)⟩

end CFMPA.Quant.Physical.Tower

