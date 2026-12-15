import Lean_Code.Foundations.Geometry.FaceLift
import Lean_Code.Foundations.Assembly.FullFaces

namespace CFMP7
open Assembly Combinatorics Filter
open scoped Topology

namespace Combinatorics.Growing
variable {Base : Type} [Fintype Base] [Nonempty Base]
  {input : Realization.Pairing Base} {oriented : Flags.Pairing Base}
  {rel : Relabel input (Glue.pairing oriented)} {length : E oriented → ℝ} {subseq : ℕ → ℕ}

theorem pair_development_of_shellable (tower : Growing rel)
    (points : ∀ stage base, (tower.w stage base).l.Rep)
    (seven : Spec.Seven input) (limit : (canonical oriented rel).up.LimitData length)
    (mono : StrictMono subseq)
    (tends : Tendsto ((fun stage => tower.lengths stage (points stage)) ∘ subseq) atTop (𝓝 length))
    (shell : ∀ stage base, Shellable (tower.w stage base).l.ball)
    (positive : ∀ stage base cell, cell ∈ (tower.w stage base).l.ball.blocks →
      0 < Ball.A (points stage base).val cell) :
    (canonical oriented rel).up.PairDevelopment length :=
  tower.pair_development points seven limit mono tends tower.fullFaces shell positive

end Combinatorics.Growing

theorem marked_pair_of_routed_windows
    (windows : ∀ (Base : Type) [Fintype Base] [Nonempty Base] (input : Realization.Pairing Base),
      Spec.Seven input → ∀ (oriented : Flags.Pairing Base) (rel : Relabel input (Glue.pairing oriented)),
      ∃ tower : Growing rel, ∀ stage base, RoutedLevel (tower.w stage base).l)
    (rigidity : Descent.Rigidity.CrossRigidity) : Spec.Full ∧ Spec.Partial := by
  apply marked_pair_of_full_faces _ rigidity
  intro Base _ _ input seven oriented rel
  obtain ⟨tower,routed⟩ := windows Base input seven oriented rel
  exact ⟨tower,fun stage base => ⟨routed stage base,tower.fullFaces stage base⟩⟩

end CFMP7
