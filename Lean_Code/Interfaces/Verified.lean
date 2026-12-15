import Lean_Code.Interfaces.MeasureChart
import Lean_Code.Interfaces.Marked
import Lean_Code.Interfaces.Hyperboloid
import Lean_Code.Proofs.Minimality
import Lean_Code.Proofs.KleinMap
import Lean_Code.Proofs.Quant.Lower

/-! R2 Theorems 1.1, 1.3, 1.4 and §§9–10. Independent type assignments
from the actual connected manifold input. No edge-return, straightening,
orientation, local expansion, volume derivative or normalization assumptions. -/
noncomputable section
namespace CFMPA.Review.Verified
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.Spec Topology Real
open CFMPA.Local CFMPA.Oct CFMPA.Descent.PathMetric
open scoped Classical
variable {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)

theorem measured_quant
    (chart : ∀ x : FixedCore P,
      ∃ (U : Set (FixedCore P)) (r : ℝ) (_ : IsOpen U) (hx : x ∈ U) (_ : 0 < r)
        (e : U ≃ₜ {v : Fin 3 → ℝ | (v 0)^2 + (v 1)^2 + (v 2)^2 < r^2 ∧
          (x ∈ boundary (standard_compatible P) → 0 ≤ v 2)}),
        (e ⟨x,hx⟩).val = 0 ∧ ∀ z : U, z.val ∈ boundary (standard_compatible P) ↔
          x ∈ boundary (standard_compatible P) ∧ (e z).val 2 = 0)
    (d : ∀ e, 7 ≤ (Finset.univ.filter (fun s => read P s = e)).card) :
    ∃ L : Edge P → ℝ, Measured P L ∧
      (∀ K : Edge P → ℝ, (∀ e, 0 < K e) →
        (∀ e, ∑ s ∈ Finset.univ.filter (fun s => read P s = e),
            dihedral P (cosh ∘ K) s = 2*π) → K = L) ∧
      (∀ s, dihedral P (cosh ∘ L) s < 21331/6800) ∧
      (∀ e, 2.98 < degree P e * L e ∧ degree P e * L e < 25.21) ∧
      ∃ h : Spec.Closed P (cosh ∘ L),
        let c := gramOf_compatible (edgeMap P) (cosh ∘ L) h.pos
        Volume.markedMeasure c Set.univ = ENNReal.ofReal (physical P L) ∧
        Volume.markedMeasure c (Volume.skeleton c) = 0 := by
  have nr := noReturn_of_manifold P chart
  obtain ⟨L,g,u⟩ := CFMPA.main P nr d
  obtain ⟨h,_,_⟩ := g.2
  obtain ⟨ang,len⟩ := Quant.quant P nr d g
  exact ⟨L,(measured_iff P L).mpr g,fun K hp hs => u K ⟨hp,hs⟩,ang,len,h,
    Volume.total_mass g h,Volume.skeleton_null _⟩

theorem volume_asymptotic :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (S : Pairing U) [Fintype (Edge S)],
    (∀ e, M ≤ (degree S e : ℝ)) → ∀ L, Measured S L →
      |physical S L -
        (Fintype.card U * (∫ y in oct, rho y) - π^2 * (∑ e, 1/(degree S e : ℝ)) +
          ∑ t, CFMPA.Volume.Q (fun i => 2*π/degree S (read S (t,i))))|
        ≤ C * ∑ e, 1/(degree S e : ℝ)^5 := by
  obtain ⟨M,C,hM,hC,h⟩ := CFMPA.volume_asymptotic
  refine ⟨M,C,hM,hC,?_⟩
  intro U inst S inst' sev L g
  rw [← v8_eq]
  exact h S sev L ((measured_iff S L).mp g)

theorem connected_volume [Fintype (Edge P)] (connected : ConnectedSpace (FixedCore P))
    (chart : ∀ x, CFMPA.Sharp.LocalHalfSpace (boundary (standard_compatible P)) x)
    (d : ∀ e, 7 ≤ (slots P e).card) {L : Edge P → ℝ} (g : Measured P L) :
    let gap := physical P L - (∑ e, (degree P e : ℝ)*R (ell P e))/6
    let V := ∑ t, CFMPA.Volume.D (fun i => (ell P (read P (t,i)))^2)
    V/300 ≤ gap ∧ (gap = V/300 ↔ ∀ e k, degree P e = degree P k) ∧
    (∀ {U : Type} [Fintype U] (Q : Pairing U) (f : FixedCore Q ≃ₜ FixedCore P),
      (∀ z, f z ∈ boundary (standard_compatible P) ↔ z ∈ boundary (standard_compatible Q)) →
        physical P L ≤ Fintype.card U * v8) ∧
    ((∑ e, (degree P e : ℝ)*(v8 - R (ell P e)))/6 - V/300 < v8 →
      Complexity.complexity P = Fintype.card T) := by
  have conn := face_of_preconnected (standard_compatible P) connected.toPreconnectedSpace
  have nr := noReturn_of_manifold P chart
  have geom : Geometry P L := (measured_iff P L).mp g
  obtain ⟨hq,he⟩ := quantitative_volume P conn d geom
  exact ⟨hq,he,fun Q f hf => Complexity.competitor_bound P conn nr d geom Q ⟨f,hf⟩,
    Complexity.variance_criterion P conn nr d geom⟩

end CFMPA.Review.Verified
#print axioms CFMPA.Review.Verified.measured_quant
#print axioms CFMPA.Review.Verified.volume_asymptotic
#print axioms CFMPA.Review.Verified.connected_volume
#print axioms CFMPA.disagreement_full
#print axioms CFMPA.disagreement_limit
