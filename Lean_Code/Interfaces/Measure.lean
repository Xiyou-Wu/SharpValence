import Lean_Code.Proofs.Physical
import Lean_Code.Foundations.Geometry.ClosedSeam
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! R2 Theorem 1.4 and §10. The Borel volume on the actual marked quotient.
On each projective block use Lebesgue measure times the square root of the
determinant of the induced metric. Push these measures to the quotient. -/
noncomputable section
namespace CFMPA.Review.Volume
open CFMPA.Density CFMP7 CFMP7.Realization Set MeasureTheory Topology
open scoped Classical ENNReal
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}

def measure (A : Realization.Gram) : Measure Param :=
  (MeasureTheory.volume.restrict (region A)).withDensity (fun p => ENNReal.ofReal (density A p))

theorem measure_ac (A : Realization.Gram) :
    measure A ≪ MeasureTheory.volume.restrict (region A) := withDensity_absolutelyContinuous _ _

theorem measure_univ (A : Realization.Gram) :
    measure A univ = ENNReal.ofReal (Density.volume A) := by
  rw [measure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (density_integrable A)
    (Filter.Eventually.of_forall (fun _ => div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))).symm

theorem measure_metric (A : Realization.Gram) (U : Set Param) (hU : MeasurableSet U) :
    measure A U = ∫⁻ p in U ∩ region A, ENNReal.ofReal (Real.sqrt (metric A p).det) := by
  rw [measure,withDensity_apply _ hU,Measure.restrict_restrict hU]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hU.inter (region_compact A).measurableSet)] with p hp
  rw [density_eq A hp.2]

def representative (A : Realization.Gram) (p : Param) : Piece A :=
  if h : p ∈ region A then ⟨point p,h⟩
  else ⟨corner A 0 1,(corner_mem A (by decide : (0:Idx) ≠ 1)).1⟩

theorem representative_val (A : Realization.Gram) {p : Param} (hp : p ∈ region A) :
    (representative A p).val = point p := by simp [representative,hp]

theorem representative_cont (A : Realization.Gram) :
    ContinuousOn (representative A) (region A) := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_induced_rng.mpr
  exact (point_cont.comp continuous_subtype_val).congr (fun p => (representative_val A p.property).symm)

variable (c : Compatible P G)

def project (t : T) : Param → Glued c := Spec.point c t ∘ representative (G t)

theorem project_cont (t : T) : ContinuousOn (project c t) (region (G t)) := by
  exact (show Continuous (Spec.point c t) from continuous_quot_mk.comp continuous_sigmaMk).comp_continuousOn
    (representative_cont _)

section
variable [MeasurableSpace (Glued c)] [BorelSpace (Glued c)]

theorem project_meas (t : T) : AEMeasurable (project c t) (measure (G t)) :=
  ((project_cont c t).aemeasurable (region_compact _).measurableSet).mono_ac (measure_ac _)

def gluedMeasure : Measure (Glued c) :=
  Measure.sum (fun t => (measure (G t)).map (project c t))

variable [Fintype T]

theorem glued_apply {U : Set (Glued c)} (hU : MeasurableSet U) :
    gluedMeasure c U = ∑ t, measure (G t) (project c t ⁻¹' U) := by
  rw [gluedMeasure,Measure.sum_apply _ hU,tsum_fintype]
  exact Finset.sum_congr rfl fun t _ => Measure.map_apply_of_aemeasurable (project_meas c t) hU

theorem glued_univ (o : ∀ t, Ordinary (G t)) :
    gluedMeasure c univ = ENNReal.ofReal (∑ t, Density.volume (G t)) := by
  rw [glued_apply c MeasurableSet.univ,
    ENNReal.ofReal_sum_of_nonneg (fun t _ => (volume_pos _ (o t)).le)]
  simp only [preimage_univ,measure_univ]

end

/-- Specify the Borel structure in the conclusion even when no measurable
space was installed on the gluing. -/
def markedMeasure : @Measure (Glued c) (borel (Glued c)) :=
  letI : MeasurableSpace (Glued c) := borel (Glued c)
  gluedMeasure c

theorem total_mass [Fintype T] {L : Spec.Edge P → ℝ} (g : Geometry P L)
    (h : Spec.Closed P (Real.cosh ∘ L)) :
    let p := gramOf_compatible (Spec.edgeMap P) (Real.cosh ∘ L) h.pos
    markedMeasure p univ = ENNReal.ofReal (physical P L) := by
  let p := gramOf_compatible (Spec.edgeMap P) (Real.cosh ∘ L) h.pos
  letI : MeasurableSpace (Glued p) := borel (Glued p)
  letI : BorelSpace (Glued p) := ⟨rfl⟩
  rw [physical_eq P g h.pos]
  exact glued_univ p h.ordinary

end CFMPA.Review.Volume
#print axioms CFMPA.Review.Volume.measure_metric
#print axioms CFMPA.Review.Volume.total_mass
