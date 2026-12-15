import Lean_Code.Foundations.Descent.TileAction
import Lean_Code.Foundations.Descent.TilePacking
import Lean_Code.Foundations.Geometry.DevelopAdjacent

namespace CFMP7.Combinatorics.Growing
open Flags Assembly Component Descent.Rigidity
open Realization (Idx)
open scoped Classical
noncomputable section

variable {T : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T} {Q : Pairing T}
  {r : Relabel P (Glue.pairing Q)} {l : E Q → ℝ}

/-- The chosen component depends only on the source edge. The deck
translation preserves this component and both kinds of labels. -/
theorem pairs_of_members (g : Growing r) (h7 : Spec.Seven P)
    (hl : (canonical Q r).up.LimitData l)
    (h : ∀ b, Nonempty (Members Q b) →
      ∃ (n : ↥(Labels r b) → Spec.V4) (t : Members Q b → Tile n),
        WallNormals n ∧ SeparateTiles t ∧ (∀ j, (t j).label = label r j) ∧
        ∀ j, Frame.slots (t j).A = Limits.X l ∘ (Component.mark Q).slot r j.val) :
    (canonical Q r).up.PairDevelopment l := by
  apply Lifts.pairs_of_packing h7 hl
  intro a e
  obtain ⟨j,s,t,ne,he⟩ := slot_exists r e
  obtain ⟨n,d,hn,hs,hq,read⟩ := h (component e) ⟨j⟩
  refine ⟨_,_,n,d,Subtype.val,permMembers a _,permLabels r a _,j,s,t,ne,read,he,?_,hn,?_,hs,?_⟩
  · exact (slot_perm r a j _).trans (congrArg (act Q a).projEdge he)
  · intro k i
    obtain ⟨v,σ,hv,H⟩ := g.paired k i
    exact ⟨v,σ,hv,fun l hl => by rw [hq,hq,H _ hl]⟩
  · intro k i
    rw [hq,hq]
    exact label_perm _ _ _ _

end
end CFMP7.Combinatorics.Growing
