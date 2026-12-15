import Lean_Code.Foundations.Assembly.WindowLimit
import Lean_Code.Foundations.Geometry.DevelopPair

namespace CFMP7
open Assembly Spec Combinatorics

theorem marked_pair_of_full_faces
    (windows : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
      Seven P → ∀ (Q : Flags.Pairing T) (rel : Relabel P (Glue.pairing Q)),
      ∃ tower : Growing rel, ∀ stage base,
        RoutedLevel (tower.w stage base).l ∧ (tower.w stage base).FullFaces)
    (rigidity : Descent.Rigidity.CrossRigidity) : Spec.Full ∧ Spec.Partial := by
  suffices full : Spec.Full from ⟨full, partial_of_full full⟩
  intro blocks _ _ pairing orient seven
  obtain ⟨oriented, numbering, compat⟩ := orient
  let rel : Relabel pairing (Glue.pairing oriented) := ⟨numbering, compat⟩
  obtain ⟨tower, data⟩ := windows blocks pairing seven oriented rel
  obtain ⟨lengths, limit, points, subseq, mono, control, tends⟩ :=
    window_limit seven tower (fun stage base => (data stage base).1)
  have development := tower.pair_development points seven limit mono tends
    (fun stage base => (data stage base).2)
    (fun stage base => (data stage base).1.1)
    (fun stage base cell member => ((control stage base).2.2.1 cell member).1)
  obtain ⟨_, _, _, closed⟩ := Lifts.closed_of_pairs rigidity seven limit development
  exact closed.realized ⟨oriented, numbering, compat⟩

end CFMP7
