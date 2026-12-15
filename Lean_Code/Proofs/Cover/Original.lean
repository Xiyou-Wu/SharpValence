import Lean_Code.Proofs.Cover.RawTurn

/-! R2 §§3–4. A single marked tetrahedron fixes the identification
of the full expansion with the given chamber. Project the topological
edges before straightening, with the original disk arcs. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMPA.Cover.Truncated CFMP7 CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open CFMPA.Quant.Axis Set Function Topology Filter CFMP7.Realization
open scoped unitInterval Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] [Nonempty T] {P : Pairing T} {Q : Flags.Pairing (T × ℤˣ)}
    (w : Tower Q) (r : Relabel (Cover.Q P) (Glue.pairing Q))
    (M : MetricTarget P) (conn : Volume.FaceConnected P) (o : Review.NoReturn P) (sev : Seven P)

include conn o sev in
theorem original_projection (c : Charts.Tile w.series) (F : Charts.Model → wallRegion M.n)
    (hF : M.Lift (Charts.label w.series c) F) :
    ∃ (e : w.body ≃ₜ wallRegion M.n) (q : w.names ≃ M.I),
      (∀ u, e (Charts.chart r w.series c u) = F u) ∧
      (∀ b, M.Lift (Charts.label w.series b) (e ∘ Charts.chart r w.series b)) ∧
      (∀ i (x : w.body), x.val i.val = 2/3 ↔ (e x).val ∈ plane (M.n (q i))) ∧
      let A := w.labeling q
      let a := A.code 0 (w.start.ang.side true)
      let b := A.code 0 (w.start.ang.side false)
      let x := A.code 0 w.start.ang.c
      let y := A.code 0 w.start.ang.d
      Nonempty (Poles M.n a b) ∧ A.atRim 0 x y ∧ Off a b x ∧ Off a b y ∧
      ∀ p : Poles M.n a b, ∀ z ∈ interior (wallRegion M.n),
      ∀ C : Set H, IsCompact C →
      ∀ᶠ l in atTop,
        (∀ u v, A.atRim (l+1) u v → ∀ ξ ∈ w.edgeSet q u v, (e ξ).val ∉ C) ∧
        ∀ u v, A.atRim 0 u v → Off a b u → Off a b v →
          w.StableAt q e p M.hn (p.alignment M.hn z) (l+1) u v := by
  obtain ⟨e,⟨he,lift,⟨q,walls,_⟩⟩,_⟩ := Charts.chamber r w.series M conn o sev c F hF
  obtain ⟨J,t,B,β,hB,hβ,mounted,g,gap⟩ := raw_setup w r M e q lift walls conn o sev
  refine ⟨e,q,he,lift,walls,?_⟩
  intro A a b x y
  refine ⟨?_,⟨_,_,⟨_,w.start.ang.faces true⟩,rfl,rfl⟩,
    ⟨(A.code _).injective.ne (w.start.ang.faces true).1.2.1,
      (A.code _).injective.ne (w.start.ang.faces false).1.2.1⟩,
    ⟨(A.code _).injective.ne (w.start.ang.faces true).1.2.2.1,
      (A.code _).injective.ne (w.start.ang.faces false).1.2.2.1⟩,?_⟩
  · have ne : a ≠ b := g.hab
    apply poles_exist M.hn ne
    obtain ⟨j,⟨i,hi⟩,⟨k,hk⟩⟩ := g.ne
    have hne : i ≠ k := fun h => ne (hi.symm.trans ((congrArg (t j).label h).trans hk))
    change (t j).label i = a at hi
    change (t j).label k = b at hk
    rw [←hi,←hk,Tile.product]
    exact edge_gt_one _ hne
  intro p z hz C hc
  exact (raw_escape (q := q) e C hc).and
    (mounted.turn g hβ gap hB p (p.alignment_inside M.hn hz)
      (A.mem.mpr ⟨_,rfl⟩) (A.mem.mpr ⟨_,rfl⟩))

end CFMPA.Quant.Physical.Tower
#print axioms CFMPA.Quant.Physical.Tower.original_projection

