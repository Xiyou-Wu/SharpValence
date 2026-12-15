import Lean_Code.Proofs.Cover.BoundaryPlanes
import Lean_Code.Proofs.Cover.LocalFinite
import Lean_Code.Proofs.Descent.ChamberLength

/-! R2 §3 lines 383–425. The actual expanding tower, the arbitrary
marked chamber and the length readings on every occurrence, together. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Kernel CFMP7.Realization CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open Set Function Topology Filter Layers Truncated
open scoped Classical
variable {T : Type} [Fintype T] [Nonempty T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A)) (s : Series A)
  (M : MetricTarget P) (conn : Volume.FaceConnected P) (o : Review.NoReturn P) (sev : Seven P)

omit [Nonempty T] in
def corner (b : Tile s) (i : Idx) : ↥(vertices s) :=
  ⟨code r b.2 i,mem_iUnion.mpr ⟨b.1,vert r b.2 i,rfl⟩⟩

omit [Nonempty T] in
theorem compact_image (e : ↥(K s) ≃ₜ wallRegion M.n) {C : Set ↥(wallRegion M.n)} (hc : IsCompact C) :
    ∀ᶠ n in atTop, C ⊆ interior (e '' layer s n) := by
  filter_upwards [compact_eventually s (e.isCompact_preimage.mpr hc)] with n h
  rw [←e.image_interior]
  exact fun z hz => ⟨_,h (show e.symm z ∈ e ⁻¹' C by simpa),e.apply_symm_apply _⟩

include conn o sev in
theorem chamber_walls (e : ↥(K s) ≃ₜ wallRegion M.n)
    (lift : ∀ b, M.Lift (label s b) (e ∘ chart r s b)) :
    ∃! q : ↥(vertices s) ≃ M.I, ∀ v (x : ↥(K s)),
      x.val v.val = 2/3 ↔ (e x).val ∈ plane (M.n (q v)) := by
  letI := M.metric
  apply wall_labels s M.hn e
  intro x
  obtain ⟨b,u,rfl⟩ := chart_surj r s x
  have hf := noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp o)
  have he : M.π (e (chart r s b u)) = M.homeo ((atlas r s hf).p (chart r s b u)) := by
    rw [show (atlas r s hf).p (chart r s b u) = base P (label s b) u from (atlas r s hf).project b u]
    exact (lift b).2 u
  rw [←marked r s hf,M.hn.frontier,mem_iUnion,←M.boundary_iff conn o sev,he]
  exact (M.homeo.injective.mem_set_image).symm

include conn o sev in
theorem chamber (b : Tile s) (F : Model → wallRegion M.n) (hF : M.Lift (label s b) F) :
    ∃! e : ↥(K s) ≃ₜ wallRegion M.n,
      (∀ u, e (chart r s b u) = F u) ∧ (∀ c, M.Lift (label s c) (e ∘ chart r s c)) ∧
      ∃! q : ↥(vertices s) ≃ M.I, ∀ v (x : ↥(K s)),
        x.val v.val = 2/3 ↔ (e x).val ∈ plane (M.n (q v)) := by
  letI := M.metric
  letI := wall_contractible (F center)
  letI := (Descent.PathMetric.core_preconnected_iff P).mpr conn
  have hf := noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp o)
  have H (c : Tile s) (u) : (atlas r s hf).p (chart r s c u) = base P (label s c) u :=
    (atlas r s hf).project c u
  obtain ⟨e,⟨he,hp⟩,uniq⟩ := identify r s hf (M.cover.homeomorph_comp M.homeo.symm)
    b F hF.1 (fun _ => M.homeo.symm_apply_eq.mpr (hF.2 _))
  have hl (c) : M.Lift (label s c) (e ∘ chart r s c) :=
    ⟨e.continuous.comp (chart_cont r s c),
      fun u => M.homeo.symm_apply_eq.mp ((hp _).trans (H c u))⟩
  refine ⟨e,⟨he,hl,chamber_walls r s M conn o sev e hl⟩,fun e' h => uniq e' ⟨h.1,?_⟩⟩
  intro x
  obtain ⟨c,u,rfl⟩ := chart_surj r s x
  rw [H]
  exact M.homeo.symm_apply_eq.mpr ((h.2.1 c).2 u)

include conn o sev in
theorem chamber_readings (e : ↥(K s) ≃ₜ wallRegion M.n)
    (lift : ∀ b, M.Lift (label s b) (e ∘ chart r s b))
    (q : ↥(vertices s) ≃ M.I)
    (hq : ∀ v (x : ↥(K s)), x.val v.val = 2/3 ↔ (e x).val ∈ plane (M.n (q v))) :
    ∃ L, Geometry P L ∧ (∀ R, Equations P R → R = L) ∧
      ∀ b, ∃ t : CFMP7.Descent.Rigidity.Tile M.n,
        M.Readings L (label s b) t ∧ ∀ i, t.label i = q (corner r s b i) := by
  obtain ⟨L,hL,hU,h⟩ := M.cover_length conn o sev
  refine ⟨L,hL,hU,fun b => ?_⟩
  obtain ⟨t,ht,he⟩ := (h _).2 _ (lift b)
  refine ⟨t,ht,fun i => ?_⟩
  obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 4, ∃ j, i ≠ j) i
  obtain ⟨x,⟨hx,h0⟩,_⟩ := Family.Weak.Model.corner j i hj
  let z : Model := ⟨x,hx⟩
  apply Review.Walls.unique M.hn ((he z i).mpr h0)
  apply (hq _ _).mp
  change extend (code r b.2) z (code r b.2 i) = 2/3
  rw [eval]
  exact (Family.Weak.Model.panel_coord x hx i).mp h0

end CFMPA.Cover.Charts

