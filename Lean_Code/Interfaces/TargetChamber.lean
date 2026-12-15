import Lean_Code.Proofs.Descent.ChamberLength
import Lean_Code.Proofs.Local.Valences

/-! R2 §7. Pull back every target wall projection through the
straightening isometry. The family of all block lifts then lives on
the given wall region, with the original target planes. -/
noncomputable section
namespace CFMPA.Descent.Marking.MetricTarget
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
attribute [local instance] MetricTarget.metric
variable {V : Type} {P : Pairing V} {A : V → Realization.Gram}
    {c : Compatible P A} {d : MetricSpace (Glued c)}
    (M : MetricTarget P) {q : wallRegion M.n → Glued c}

theorem pull_metric (ht : metricTopology d = (inferInstance : TopologicalSpace (Glued c)))
    (dy : @Intrinsic (Glued c) d)
    (chart : letI := d; ∀ y, LocalChart (boundary c) y)
    (pieces : LocalPieces c d) (ord : ∀ t, Ordinary (A t))
    (F : letI := M.metric; Glued c ≃ₜ M.Y)
    (hf : letI := M.metric; ∀ x y, dist (F x) (F y) = @dist _ d.toDist x y) :
    Kojima.Chamber c d M.n (F.symm ∘ M.π) := by
  letI := M.metric
  apply chamber_of_cover ht dy chart pieces ord M.hn
    (M.cover.homeomorph_comp F.symm) (F.symm.surjective.comp M.onto)
  intro x
  filter_upwards [M.radial x] with y hy
  rw [←hf,Function.comp_apply,Function.comp_apply,F.apply_symm_apply,F.apply_symm_apply]
  exact hy

private theorem to_block (C : Kojima.Chamber c d M.n q) (t : V)
    (b : Tile M.n) (hb : b.A = A t)
    (pp : ∀ (z : Piece (A t)) (y : Piece b.A), z.val = y.val →
      q (blockLift M.hn b y) = point c t z) :
    ∃ a : BlockLift c q, a.base = t ∧ (C.tile a).label = b.label := by
  let cv (z : Piece (A t)) : Piece b.A := ⟨z.val,by rw [hb]; exact z.property⟩
  have hc : Continuous cv := continuous_subtype_val.subtype_mk _
  let a : BlockLift c q := ⟨t,blockLift M.hn b ∘ cv,(blockLift_cont _ _).comp hc,
    fun z => pp z _ rfl⟩
  refine ⟨a,rfl,funext fun i => ?_⟩
  obtain ⟨j,ne⟩ := exists_ne i
  let z : Piece (A t) := ⟨_,(corner_mem _ ne.symm).1⟩
  have h : (C.tile a).point C.hn z ∈ plane (M.n ((C.tile a).label i)) :=
    ((C.tile a).mem_plane _ _ _).mpr ⟨i,rfl,(corner_mem _ ne.symm).2⟩
  rw [C.point_eq] at h
  have e : row b.A (cv z).val i = 0 := by
    change row b.A z.val i = 0
    rw [hb]
    exact (corner_mem _ ne.symm).2
  have h' : (a.f z).val ∈ plane (M.n (b.label i)) :=
    (b.mem_plane M.hn (cv z) _).mpr ⟨i,rfl,e⟩
  by_contra hn
  exact Set.disjoint_left.mp (M.hn.boundary.1 hn) h h'

/-- The labeling is that of an arbitrary original lift, including
the preimages of all four truncation triangles. -/
theorem original_lifts
    (F : letI := M.metric; Glued c ≃ₜ M.Y)
    (C : Kojima.Chamber c d M.n (F.symm ∘ M.π))
    (images : letI := M.metric
              ∀ t, StraightImages M.hn M.π (A t)
                ((fixedCoreHomeomorph c).trans M.homeo ∘ point c t) (F ∘ point c t))
    (t : V) :
    (∃ h, M.Lift t h) ∧ ∀ h, M.Lift t h →
      ∃ a : BlockLift c (F.symm ∘ M.π), a.base = t ∧
        ∀ z i, (h z).val ∈ plane (M.n ((C.tile a).label i)) ↔ row standard z.val i = 0 := by
  letI := M.metric
  let e := blockHomeomorph (A t) standard
  obtain ⟨⟨k,ck,hk⟩,straight⟩ := images t
  have eq (z) : M.π (k z) = M.homeo (point (standard_compatible P) t (e z)) := hk z
  constructor
  · exact ⟨k ∘ e.symm,ck.comp e.symm.continuous,fun z =>
      (eq _).trans (by rw [e.apply_symm_apply])⟩
  intro h hh
  obtain ⟨b,hb,hc,proj⟩ := straight (h ∘ e) (hh.1.comp e.continuous) (fun z => hh.2 (e z))
  obtain ⟨a,ha,lab⟩ := M.to_block C t b hb (fun z y hy => by
    change F.symm (M.π _) = _
    rw [← proj z y hy,Function.comp_apply,F.symm_apply_apply])
  refine ⟨a,ha,fun z i => ?_⟩
  rw [lab]
  obtain ⟨x,rfl⟩ := e.surjective z
  exact (hc x i).trans (change_cut_iff standard x.property).symm

end CFMPA.Descent.Marking.MetricTarget
#print axioms CFMPA.Descent.Marking.MetricTarget.original_lifts
