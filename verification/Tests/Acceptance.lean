import Showcase_WithProofs
import Lean_Code.Interfaces
import Lean_Code.Interfaces.Marked
import Lean_Code.Proofs.Physical
import Lean_Code.Proofs.SchlafliSum
import Lean_Code.Proofs.Local.Canonical
import Lean_Code.Proofs.Family.Pairs
import Lean_Code.Proofs.Sharp.Expanded
import Lean_Code.Proofs.B175.Final
import Lean_Code.Proofs.B175.Paper
import Lean_Code.Proofs.Quant.Lower
import Lean_Code.Proofs.Hessian.OctBound
import Lean_Code.Proofs.Local.Tilts
import Lean_Code.Proofs.Hessian.Spacing
import Lean_Code.Proofs.Volume.Transfer
import Lean_Code.Interfaces.Affine
import Lean_Code.Interfaces.Witness175
import Lean_Code.Proofs.Minimum
import Lean_Code.Proofs.Local.Nine
import Lean_Code.Proofs.Differences
import Lean_Code.Interfaces.Expected
import Lean_Code.MainTheorem

open CFMP7 CFMP7.Realization CFMP7.Spec
open CFMPA.Review
open scoped Classical

theorem accepted_main : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Pairing T),
    (∀ t j k, j ≠ k → ¬ Relation.EqvGen (Cross P) (t,j,k) (t,k,j)) →
    (∀ e, 7 ≤ (Finset.univ.filter (fun s => read P s = e)).card) →
    ∃ L : Spec.Edge P → ℝ, Measured P L ∧
      ∀ K : Spec.Edge P → ℝ, (∀ e, 0 < K e) →
        (∀ e, ∑ s ∈ Finset.univ.filter (fun s => read P s = e),
          dihedral P (fun a => Real.cosh (K a)) s = 2 * Real.pi) → K = L := by
  intro T _ _ P h d
  obtain ⟨L,g,u⟩ := CFMPA.main P h d
  exact ⟨L, (measured_iff P L).mpr g, fun K p t => u K ⟨p,t⟩⟩

example : Expected := accepted_main
#print axioms accepted_main
#print axioms CFMPA.main
#print axioms CFMPA.rigidity
#print axioms CFMPA.local_strict
#print axioms CFMPA.unique_geometry

theorem accepted_faces {T : Type} [Fintype T] [Nonempty T] (D : FaceData T)
    (h : Circuit.FixesEnds D.pairing)
    (d : ∀ e, 7 ≤ (Finset.univ.filter (fun s => read D.pairing s = e)).card) :
    ∃! L, Measured D.pairing L :=
  D.realizable_of_expected accepted_main h d

#print axioms accepted_faces
#print axioms CFMPA.Sharp.sharp_expanded
#print axioms CFMPA.obstruction
#print axioms CFMPA.uniform_lengths
#print axioms CFMPA.Nine.nine
#print axioms CFMPA.Change.difference_positive
#print axioms CFMPA.Change.difference_decreases

theorem accepted_quant {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)
    (h : ∀ t j k, j ≠ k → ¬ Relation.EqvGen (Cross P) (t,j,k) (t,k,j))
    (d : ∀ e, 7 ≤ (Finset.univ.filter (fun s => read P s = e)).card) :
    ∃ L, Measured P L ∧ (∀ s, dihedral P (Real.cosh ∘ L) s < 21331/6800) ∧
      ∀ e, 2.98 < degree P e * L e ∧ degree P e * L e < 25.21 := by
  obtain ⟨L,g,_⟩ := CFMPA.main P h d
  exact ⟨L,(measured_iff P L).mpr g,CFMPA.Quant.quant P h d g⟩

open CFMPA.Sharp in
theorem accepted_sharp : IsLeast {n : ℕ |
    ∀ (T : Type) [Fintype T] [Nonempty T] (P : Pairing T),
    OrientedManifold P →
    (∃ a : Angles T, (∀ s, 0 < a s) ∧
      (∀ e, ∑ s ∈ slots P e, a s = 2 * Real.pi) ∧
      ∀ x, ∑ s ∈ CFMPA.Sharp.star x, a s < Real.pi) →
    (∀ e, n ≤ (Finset.univ.filter (fun s => read P s = e)).card) →
    Realized P} 7 := CFMPA.B175.sharp

#print axioms accepted_quant
#print axioms accepted_sharp
#print axioms CFMPA.B175.example_bad
#print axioms CFMPA.Local.asymptotic
#print axioms CFMPA.Oct.regular_limit
#print axioms CFMPA.Oct.v8_eq
#print axioms CFMPA.Oct.v8_bound
#print axioms CFMPA.Tilt.strict_word
#print axioms CFMPA.Change.difference_asymptotic
#print axioms CFMPA.Volume.volume_normalized
#print axioms CFMPA.Volume.qua_normalized
#print axioms CFMPA.Density.Flux.variation_eq
#print axioms CFMPA.Family.V_window
#print axioms CFMPA.Family.V_asymptotic
#print axioms CFMPA.Kojima.word
#print axioms CFMPA.Kojima.nine
#print axioms CFMPA.Kojima.two
#print axioms CFMPA.Density.blockVolume_deriv
#print axioms CFMPA.physical_eq
#print axioms CFMPA.proposition_two
#print axioms CFMPA.volume_asymptotic
#print axioms CFMPA.quantitative_volume
#print axioms CFMPA.sandwich
#print axioms CFMPA.family_volume

theorem accepted_topological {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)
    (chart : ∀ x, CFMPA.Sharp.LocalHalfSpace (Spec.boundary (Kernel.standard_compatible P)) x)
    (seven : ∀ e, 7 ≤ (Finset.univ.filter (fun s => read P s = e)).card) :
    ∃ L : Spec.Edge P → ℝ, Measured P L ∧
      ∀ K : Spec.Edge P → ℝ, (∀ e, 0 < K e) →
        (∀ e, ∑ s ∈ Finset.univ.filter (fun s => read P s = e),
          dihedral P (fun a => Real.cosh (K a)) s = 2*Real.pi) → K = L :=
  manifold_main P chart seven

#print axioms accepted_topological
#print axioms CFMPA.Review.marked_main

#print axioms CFMPA.Complexity.competitor_bound
#print axioms CFMPA.Complexity.variance_criterion
#print axioms CFMPA.Complexity.eventual_minimal
#print axioms CFMPA.Complexity.word_minimal
#print axioms CFMPA.disagreement_full
#print axioms CFMPA.disagreement_limit
#print axioms CFMPA.Review.Verified.connected_volume
#print axioms CFMPA.Review.Verified.measured_quant
#print axioms CFMPA.Review.Verified.volume_asymptotic
#print axioms CFMPA.all_orders
#print axioms CFMPA.Oct.v8_lobachevsky
#print axioms CFMPA.Family.Weak.full_model
#print axioms CFMPA.Family.b_formula
#print axioms CFMPA.Family.b_order_formula
#print axioms CFMPA.Kojima.WordSpace.rigid
#print axioms CFMPA.Kojima.WordSpace.homeomorphic_iff
#print axioms CFMPA.Kojima.cone_overlap
#print axioms CFMPA.Sharp.actual_winding
#print axioms CFMPA.Sharp.signed_surface_homeo
#print axioms CFMPA.Family.thm_pairs
#print axioms CFMPA.Kojima.all_valences
#print axioms CFMPA.Descent.Marking.turn_marking
#print axioms CFMPA.Sharp.turn_surface
#print axioms CFMPA.Quant.Axis.Poles.turn_lift
#print axioms CFMPA.Annulus.annulus
#print axioms CFMPA.Radial.grouped
#print axioms CFMPA.Cover.Truncated.layer_ball
#print axioms CFMPA.Cover.Stellar.subdivision
#print axioms CFMPA.Cover.Charts.universal
#print axioms CFMPA.Quant.Physical.Tower.turnbound
#print axioms CFMPA.Quant.Physical.Tower.annulus_witness
#print axioms CFMPA.Quant.Physical.Tower.Address.splitting
#print axioms CFMPA.Kojima.corollary
#print axioms CFMPA.uniform_strict
#print axioms CFMPA.prescribed
#print axioms CFMPA.Family.mismatch
#print axioms CFMPA.relative_expansion
#print axioms CFMPA.relative_variance
#print axioms CFMPA.Quant.Physical.Tower.splitting_at
#print axioms CFMPA.Descent.Marking.MetricTarget.target_turns
#print axioms CFMPA.Quant.Rows.Loop.cumulative
#print axioms CFMPA.Dir.dirichlet_area
#print axioms CFMPA.Sharp.lemma72
#print axioms CFMPA.Six.all_six
#print axioms CFMPA.Oct.Opening.total_volume
#print axioms CFMPA.Oct.Opening.pinch
#print axioms CFMPA.Descent.Marking.MetricTarget.target_winding
#print axioms CFMPA.Annulus.HalfAngle.tight_bounds
#print axioms CFMPA.Quant.Physical.Cycle.cyclic_upper
#print axioms CFMPA.Quant.Physical.Tower.angular_lower
#print axioms CFMPA.Quant.Rows.Loop.all_uniform
#print axioms CFMPA.Volume.upper_ftc
#print axioms CFMPA.Volume.qua_integral
#print axioms CFMPA.Review.Words.six_spaces
#print axioms CFMPA.Review.Words.six_cores
#print axioms CFMPA.B175.flat_solution
#print axioms CFMPA.Global.strict_min
#print axioms CFMPA.Global.energy_hessian
#print axioms CFMPA.Global.Schur.schur
#print axioms CFMPA.Sharp.lemma72_actual
#print axioms CFMPA.Volume.Series.w_lp
#print axioms CFMPA.Sharp.from_local_chart
#print axioms CFMPA.Development.developed
#print axioms CFMPA.Descent.Marking.chart_straighten
#print axioms CFMPA.Descent.Marking.chart_turns
#print axioms CFMPA.Descent.Marking.unique_isometry
#print axioms CFMPA.Descent.Marking.marked_rigidity
#print axioms CFMPA.Kojima.prop_canonical
#print axioms CFMPA.Kojima.geometric_metric
#print axioms CFMPA.Kojima.geometric_iff
#print axioms CFMPA.Review.Surface.turn_area
#print axioms CFMPA.Volume.Series.Disc.closed_disc
#print axioms CFMPA.Volume.Series.Disc.real_disc
#print axioms CFMPA.Family.Oriented.density_action
#print axioms CFMPA.Quant.Physical.Example.valence_eight
#print axioms CFMPA.Cover.Charts.chamber_readings
#print axioms CFMPA.Sharp.actualEuler_cells
#print axioms CFMPA.Global.energy_C1
#print axioms CFMPA.Quant.Axis.Poles.bent_turns
#print axioms CFMPA.Hessian.Closed.quadratic
#print axioms CFMPA.Hessian.Closed.integral
#print axioms CFMPA.Quant.Physical.Tower.original_projection
#print axioms CFMPA.Quant.Physical.Tower.StableAt.compare
#print axioms CFMPA.Hessian.trace_origin
#print axioms CFMPA.Hessian.C_entire

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
/-- The actual 175 tetrahedra, with all edge multiplicities. -/
theorem accepted_175 :
    ∃ Q : Pairing (Fin 175), CFMPA.Sharp.OrientedManifold Q ∧
    (∃ a, CFMPA.Sharp.Strict Q a) ∧
    (∃ w : Spec.Edge Q ≃ Fin 147, ∀ e, (slots Q e).card =
      if (w e).val < 144 then 6 else if (w e).val = 144 then 20 else 83) ∧
    ¬ ∃ L, Measured Q L := by
  obtain ⟨Q,hs,_,hc,ht,hb,conn,ch,bconn,⟨a,pos,sm,atv⟩,w,bad⟩ := Witness.example_175
  refine ⟨Q,⟨hs,hc,ht,hb,conn,ch,bconn⟩,⟨a,pos,sm,?_⟩,w,bad⟩
  intro x
  have eq : Finset.univ.filter (fun s : Fin 175 × Fin 6 =>
      x.1 = s.1 ∧ (x.2 = (Slot.endpoints s.2).1 ∨ x.2 = (Slot.endpoints s.2).2)) =
      CFMPA.Sharp.star x := by
    ext k
    simp only [Finset.mem_filter,CFMPA.Sharp.star,CFMPA.Sharp.touches]
  rw [← eq]
  exact atv x

#print axioms accepted_175
#print axioms CFMPA.Review.Witness.example_175
#print axioms CFMPA.B175.Paper.fans
#print axioms CFMPA.B175.Paper.table_one
#print axioms CFMPA.B175.valences
#print axioms CFMPA.B175.edge_count
#print axioms CFMPA.B175.sharp

example : CFMPA.Review.Expected := SharpValence.main

#print axioms SharpValence.main
#print axioms SharpValence.sharp
