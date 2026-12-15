import Lean_Code.Foundations.Shared.Edges

/-! R2 lines 54, 212, 301–305. A directed local edge records which end is first.
The equivalence closure allows crossings in either direction, including self-gluings.
Diagonal pairs have no incidence and are never tested. -/
namespace CFMPA.Review
open CFMP7 CFMP7.Realization
variable {T : Type} (P : Pairing T)

abbrev Dart (T : Type) := T × Idx × Idx

inductive Cross : Dart T → Dart T → Prop
  | face (t : T) (i j k : Idx) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) :
      Cross (t,j,k) (P.mate t i, P.label t i j, P.label t i k)

/-- No path through faces incident to an edge interchanges its two ends. -/
def NoReturn : Prop :=
  ∀ (t : T) (j k : Idx), j ≠ k → ¬ Relation.EqvGen (Cross P) (t,j,k) (t,k,j)

/-- An orientation for each edge, not an orientation of the 3-manifold. -/
def Coherent : Prop :=
  ∃ f : T → Idx → Idx → Bool,
    (∀ t j k, j ≠ k → f t j k ≠ f t k j) ∧
    (∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
      f t j k = f (P.mate t i) (P.label t i j) (P.label t i k))

end CFMPA.Review
