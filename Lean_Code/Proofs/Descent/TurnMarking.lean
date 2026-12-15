import Lean_Code.Proofs.Descent.ChamberBase
import Lean_Code.Proofs.FullModel
import Lean_Code.Proofs.Family.Chamber

/-! R2, proposition turn:marking (1843–1851). Fix the realized metric
before quantifying over the given hyperbolic chamber metric. Every
marking is homotopic through maps of pairs to a global isometry. On
every lift its restriction to a block is the projection of the explicit
ordinary tile with prescribed wall labels. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima

/-- A compact hyperbolic manifold marked by the affine core, expressed
in terms of its lifted metric and the labelled wall region of §3. -/
structure MetricTarget {V : Type} (P : Pairing V) where
  Y : Type
  metric : MetricSpace Y
  intrinsic : @Intrinsic Y metric
  homeo : letI := metric
          FixedCore P ≃ₜ Y
  I : Type
  n : I → V4
  π : wallRegion n → Y
  hn : WallNormals n
  cover : letI := metric
          IsCoveringMap π
  onto : Function.Surjective π
  radial : letI := metric
           ∀ x, ∀ᶠ y in 𝓝 x, Real.cosh (dist (π x) (π y)) = -lorentz (vec x) (vec y)

variable {V : Type} {P : Pairing V} {A : V → Realization.Gram}

private theorem package {X W : Type} [tx : TopologicalSpace X] (d : MetricSpace X)
    (ht : metricTopology d = tx) (dx : @Intrinsic X d)
    (f : FixedCore P ≃ₜ X) {n : W → V4} {p : wallRegion n → X}
    (S : Chamber n p (@dist _ d.toDist)) : Nonempty (MetricTarget P) := by
  subst tx
  exact ⟨⟨X,d,dx,f,W,n,p,S.hn,S.cover,S.onto,S.radial⟩⟩

theorem MetricTarget.chamber [Fintype V] (M : MetricTarget P) :
    letI := M.metric
    Chamber M.n M.π dist := by
  letI := M.metric
  letI := glued_compact (standard_compatible P)
  letI := M.homeo.compactSpace
  exact Chamber.of_compact M.hn M.cover M.onto M.radial

def Straightened [Fintype V] (c : Compatible P A) (d : MetricSpace (Glued c)) (M : MetricTarget P) : Prop :=
  letI := M.metric
  Conclusion ((fixedCoreHomeomorph c).trans M.homeo) M.chamber d
    (M.homeo '' boundary (standard_compatible P))

theorem all_targets [Fintype V] [Nonempty V] {c : Compatible P A} {d : MetricSpace (Glued c)}
    (S : Family.Weak.Model c d) (ht : metricTopology d = (inferInstance : TopologicalSpace (Glued c)))
    (dx : @Intrinsic (Glued c) d) :
    Nonempty (MetricTarget P) ∧ ∀ M : MetricTarget P, Straightened c d M := by
  refine ⟨package d ht dx (fixedCoreHomeomorph c).symm (chamberOf S),?_⟩
  intro M
  letI := M.metric
  apply straighten _ M.chamber S ht dx M.intrinsic
  intro z hz
  exact ⟨_,(boundary_iff c (standard_compatible P) z).mpr hz,rfl⟩

/-- The same lengths, geometric marked gluing and intrinsic metric
work simultaneously for every target. No orientability assumption. -/
theorem turn_marking [Fintype V] [Nonempty V] (P : Pairing V)
    (conn : Volume.FaceConnected P) (o : Review.NoReturn P) (sev : Seven P) :
    ∃ L, Geometry P L ∧ (∀ K, Equations P K → K = L) ∧
      ∃ s : Closed P (Real.cosh ∘ L),
        let c := gramOf_compatible (edgeMap P) _ s.pos
        ∃ d : MetricSpace (Glued c),
          metricTopology d = (inferInstance : TopologicalSpace (Glued c)) ∧ LocalPieces c d ∧
          (letI := d
           CompleteSpace (Glued c) ∧ FiniteVolume (Glued c) ∧
             (∀ x, LocalChart (boundary c) x) ∧ Intrinsic (Glued c)) ∧
          Nonempty (MetricTarget P) ∧ ∀ M : MetricTarget P, Straightened c d M := by
  obtain ⟨L,geo,hL,s,d,ht,lp,cp,fin,ch,dx⟩ := PathMetric.intrinsic_of_faces P conn o sev
  obtain ⟨S⟩ := Family.Weak.full_model P conn o sev geo s.pos d lp
  exact ⟨L,geo,hL,s,d,ht,lp,⟨cp,fin,ch,dx⟩,all_targets S ht dx⟩

end CFMPA.Descent.Marking
