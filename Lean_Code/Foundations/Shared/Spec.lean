import Lean_Code.Foundations.Shared.Chart
import Lean_Code.Foundations.Shared.Edges
import Lean_Code.Foundations.Geometry.Kernel

/-! R1 lines 31–37. No planarity, packing, rigidity or global metric is an input. -/
noncomputable section
namespace CFMP7.Spec
open Realization

variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}

def point (p : Compatible P G) (t : T) (x : Piece (G t)) : Glued p :=
  Quot.mk (Seam p) ⟨t,x⟩

def boundary (p : Compatible P G) : Set (Glued p) :=
  {z | ∃ (t : T) (x : Piece (G t)) (i : Idx), row (G t) x.val i = 0 ∧ point p t x = z}

/-- Agreement of the ambient metric with the marked hyperbolic pieces locally.
The whole immersed block need not embed in its self-glued quotient. -/
def LocalPieces (p : Compatible P G) (m : MetricSpace (Glued p)) : Prop :=
  letI := m
  ∀ (t : T) (x : Piece (G t)), ∃ U : Set (Piece (G t)), IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, ∀ z ∈ U,
      Real.cosh (dist (point p t y) (point p t z)) = distCosh (G t) y.val z.val

def metricTopology {X : Type} (m : MetricSpace X) : TopologicalSpace X :=
  letI := m
  inferInstance

def Atlas (p : Compatible P G) : Prop :=
  ∃ m : MetricSpace (Glued p), metricTopology m = (inferInstance : TopologicalSpace (Glued p)) ∧
    LocalPieces p m ∧ (letI := m
                       CompleteSpace (Glued p) ∧ FiniteVolume (Glued p) ∧
                       ∀ x, LocalChart (boundary p) x)

def Marked (p : Compatible P G) : Prop :=
  (∀ t, IsCompact {x | Block (G t) x}) ∧
  (∀ t i (x y : Face (G t) i),
    distCosh (G (P.mate t i)) ((p t i).faceEquiv x).val ((p t i).faceEquiv y).val =
      distCosh (G t) x.val y.val) ∧
  (∃ h : Glued p ≃ₜ Kernel.FixedCore P, ∀ x : Pieces G,
    h (Quot.mk (Seam p) x) = Quot.mk (Seam (Kernel.standard_compatible P))
      (Kernel.overall G (fun _ => Kernel.standard) x))

theorem marked_pieces (p : Compatible P G) : Marked p :=
  ⟨fun t => compact_block (G t), fun t i => face_distCosh (p t i),
    Kernel.fixedCoreHomeomorph p, Kernel.fixedCore_marked p⟩

variable [Fintype T]

def Realized (P : Pairing T) : Prop :=
  ∃ (X : Edge P → ℝ) (s : Closed P X),
    let p := gramOf_compatible (edgeMap P) X s.pos
    Marked p ∧ Atlas p

def EmptyLocus (P : Pairing T) (ideal : Set (T × Idx)) (zero : Set (Edge P)) : Prop :=
  ideal = ∅ ∧ zero = ∅ ∧ Realized P

def Full : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Pairing T),
    Orientable P → Seven P → Realized P

def Partial : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Pairing T),
    Orientable P → Seven P → ∃ ideal zero, EmptyLocus P ideal zero

theorem partial_of_full (h : Full) : Partial :=
  fun T _ _ P o d => ⟨∅,∅,rfl,rfl,h T P o d⟩

end CFMP7.Spec
