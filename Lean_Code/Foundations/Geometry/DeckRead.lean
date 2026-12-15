import Lean_Code.Foundations.Descent.DeckLift
import Lean_Code.Foundations.Assembly.CheckTower

noncomputable section
namespace CFMP7.Combinatorics.Growing
open Flags Assembly Component Filter Frame.Develop
open scoped Classical Topology

variable {T : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T} {Q : Pairing T}
  {rel : Relabel P (Glue.pairing Q)} {lengths : E Q → ℝ} {subseq : ℕ → ℕ}

theorem deck_development (tower : Growing rel) (point : ∀ index base, (tower.w index base).l.Rep)
    (seven : Spec.Seven P) (limit : (canonical Q rel).up.LimitData lengths)
    (mono : StrictMono subseq)
    (tends : Tendsto ((fun index => tower.lengths index (point index)) ∘ subseq) atTop (𝓝 lengths))
    (shell : ∀ index base, Shellable (tower.w index base).l.ball)
    (pos : ∀ index base cell, cell ∈ (tower.w index base).l.ball.blocks →
      0 < Ball.A (point index base).val cell) : (canonical Q rel).up.DeckDevelopment lengths := by
  apply Lifts.deck_of_packing seven limit
  obtain ⟨refinement,strict,retained,develop⟩ := tower.common_development point limit mono tends shell pos
  intro move edge
  obtain ⟨cell,first,last,ne,source⟩ := slot_exists rel edge
  let base := component edge
  obtain ⟨normal,tile,convergence,hn,sep,labels,reads⟩ := develop base cell
  refine ⟨_,_,normal,tile,Subtype.val,permMembers move base,permLabels rel move base,cell,first,last,
    ne,?_,source,?_,hn,?_,sep,?_⟩
  · exact reads
  · exact (slot_perm rel move cell _).trans (congrArg (act Q move).projEdge source)
  · intro other index
    obtain ⟨adjacent,reorder,diff,agree⟩ := tower.paired other index
    exact ⟨adjacent,reorder,diff,fun side distinct => by rw [labels,labels,agree _ distinct]⟩
  · intro other index
    rw [labels,labels]
    exact label_perm _ _ _ _

end CFMP7.Combinatorics.Growing
