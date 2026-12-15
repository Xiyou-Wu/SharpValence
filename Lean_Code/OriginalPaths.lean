import Lean_Code.Proofs
import Lean_Code.Interfaces

/- Additional acceptance test. Work on the actual bent paths of the marked
tower. The initial pole pair is the one used by the expansion; endpoints
of each branch are read from its tile, with either order allowed. -/
noncomputable section
namespace FinalTest
open CFMPA CFMPA.Cover CFMPA.Cover.Truncated CFMP7 CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open CFMPA.Quant.Axis Set Function Topology Filter CFMP7.Realization CFMPA.Kojima
open CFMPA.Quant.Physical CFMPA.Sharp CFMP7.Winding
open scoped unitInterval Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] [Nonempty T] {P : Pairing T} {Q : Flags.Pairing (T × ℤˣ)}
    (w : Tower Q) (r : Relabel (Cover.Q P) (Glue.pairing Q))
    (M : MetricTarget P) (conn : Volume.FaceConnected P) (o : Review.NoReturn P) (sev : Seven P)

set_option maxHeartbeats 1600000 in
theorem raw_bound {L : Edge P → ℝ} (geo : Geometry P L)
    {b : Tile M.n} {k : T} (readings : M.Readings L k b)
    (a : Equiv.Perm Idx) (p : Poles M.n (b.label (a 0)) (b.label (a 1)))
    (γ : Path (p.z (b.label (a 2))) (p.z (b.label (a 3))))
    (hn : ∀ i, γ i ≠ 0) (short : |variation γ| < Real.pi)
    (noRev : Review.NoReturn P) (seven : Seven P) :
    |variation γ| = dihedral P (Real.cosh ∘ L) (k,Glue.index (a 0) (a 1)) ∧
    |variation γ| < 21331/6800 ∧ (21331:ℝ)/6800 < Real.pi := by
  have ht : cornerTurn b a (variation γ) :=
    branch_of_path p.det p.iso p.aligned p.time γ.continuous hn
      (p.radius_pos M.hn _) (p.radius_pos M.hn _) γ.source γ.target
  have H (i j : Idx) (ne : i ≠ j) :
      edge b.A i j = Real.cosh (L ((edgeMap P).read k i j)) := by
    have e := (readings i j ne).2.2
    rw [b.product] at e
    exact e
  have hs : ∀ i, Frame.slots b.A i = Real.cosh (L (read P (k,i))) := by
    intro i
    fin_cases i
    · exact H 0 1 (by decide)
    · exact H 0 2 (by decide)
    · exact H 0 3 (by decide)
    · exact H 1 2 (by decide)
    · exact H 1 3 (by decide)
    · exact H 2 3 (by decide)
  obtain ⟨cl,_⟩ := geo.2
  have eq := (tile_signed ht short).1.trans (slot_read cl.pos k hs a)
  exact ⟨eq,eq.trans_lt (Tower.turnbound P noRev seven geo _).1,
    (Tower.turnbound P noRev seven geo (k,Glue.index (a 0) (a 1))).2⟩

include conn o sev in
set_option maxHeartbeats 2600000 in
theorem original_angle (c : Charts.Tile w.series) (F : Charts.Model → wallRegion M.n)
    (hF : M.Lift (Charts.label w.series c) F) :
    ∃ (L : Edge P → ℝ) (e : w.body ≃ₜ wallRegion M.n) (q : w.names ≃ M.I),
      Geometry P L ∧ (∀ K, Equations P K → K = L) ∧
      (∀ u, e (Charts.chart r w.series c u) = F u) ∧
      (∀ b, M.Lift (Charts.label w.series b) (e ∘ Charts.chart r w.series b)) ∧
      (∀ i (x : w.body), x.val i.val = 2/3 ↔ (e x).val ∈ plane (M.n (q i))) ∧
      let A := w.labeling q
      let a := A.code 0 (w.start.ang.side true)
      let b := A.code 0 (w.start.ang.side false)
      Nonempty (Poles M.n a b) ∧
      ∀ p : Poles M.n a b, ∀ z ∈ interior (wallRegion M.n),
      ∀ᶠ l in atTop, ∀ u v, A.atRim 0 u v → Off a b u → Off a b v →
        let O := p.alignment M.hn z
        w.StableAt q e p M.hn O (l+1) u v ∧
        ∀ d : Charts.Tile w.series, ∀ perm : Equiv.Perm Idx,
          let V := fun i => q (Charts.corner r w.series d (perm i))
          V 0 = a → V 1 = b → V 2 = u → V 3 = v →
          ∀ R, w.Reps q (l+1) R → ∀ s, A.Legal (l+1) 0 u v s →
          ∀ γ : Path (p.z u) (p.z v), w.Original q e p M.hn O (l+1) R s u v true true γ →
            |variation γ| = dihedral P (Real.cosh ∘ L)
               (Charts.label w.series d,Glue.index (perm 0) (perm 1)) ∧
            |variation γ| < 21331/6800 ∧ (21331:ℝ)/6800 < Real.pi := by
  obtain ⟨e,q,he,lift,walls,hp,_,_,_,late⟩ := w.original_projection r M conn o sev c F hF
  obtain ⟨L,geo,uniq,reads⟩ := Charts.chamber_readings r w.series M conn o sev e lift q walls
  refine ⟨L,e,q,geo,uniq,he,lift,walls,hp,fun p z hz => ?_⟩
  filter_upwards [late p z hz ∅ isCompact_empty] with l hl
  intro u v rim hu hv O
  have stable := hl.2 u v rim hu hv
  refine ⟨stable,?_⟩
  intro d perm V h0 h1 h2 h3 R hR s hs γ hγ
  obtain ⟨B,hB,lab⟩ := reads d
  obtain ⟨nz,_,short⟩ := (stable.2.2 R hR s hs).2 _ hγ
  have core := raw_bound M geo hB perm
  rw [lab,lab,lab,lab] at core
  change V 0 = _ at h0
  unfold V at h0 h1 h2 h3
  rw [h0,h1,h2,h3] at core
  exact core p γ nz short o sev

end FinalTest
#print axioms FinalTest.original_angle
