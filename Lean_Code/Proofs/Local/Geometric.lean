import Lean_Code.Proofs.Local.Development
import Lean_Code.Proofs.ConeOverlap
import Lean_Code.Proofs.Local.General

/-! R2 Proposition prop:canonical. The geometric quotient description
supplies no cellulation upstairs. Its unique pointed block lifts form
exactly the visible facets of the closed convex hull of wall normals. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMPA.Descent
variable {T I : Type} {P : Pairing T} {A : T → Realization.Gram} {n : I → V4}
  {c : Compatible P A} {d : MetricSpace (Glued c)} {p : wallRegion n → Glued c}
  (h : Chamber c d n p)

theorem Chamber.separate : SeparateTiles h.tile := by
  intro a b ne v w hv hw eq
  obtain ⟨x,y,hx,_,e⟩ := cone_overlap h.hn (h.tile a) (h.tile b)
    (h.ordinary _) (h.ordinary _) v w hv hw eq
  apply ne (h.distinct a b x y hx _)
  exact Subtype.ext ((h.point_eq a _).symm.trans (e.trans (h.point_eq b _)))

variable [Finite T] [Nonempty T]

theorem Chamber.decomposition (pos : ∀ t, Tilt.Positive (A t)) : Decomposes n h.hn h.tile := by
  letI := h.live
  have ha (j : BlockLift c p) : Ordinary (h.tile j).A := h.ordinary j.base
  exact Kojima.decomposition h.hn (ha := ha) (fun j i =>
    ⟨_,_,h.shares j i,Development.opposite h.shares ha h.separate j i⟩)
    (finite_shapes A h.hn h.separate (fun j => ⟨j.base,rfl⟩)) (fun j => pos j.base)

def Chamber.model (pos : ∀ t, Tilt.Positive (A t)) : Model c d where
  I := I
  J := BlockLift c p
  n := n
  hn := h.hn
  t := h.tile
  base := BlockLift.base
  eq _ := rfl
  ord j := h.ordinary j.base
  sep := h.separate
  decomp := h.decomposition pos
  π := p
  proj := h.projection

/-- All valences. The statement quantifies over the actual quotient map
and all of its pointed lifts. Neither a wall assignment for vertices
nor the existence of a single developed tetrahedron is assumed. -/
theorem geometric {L : Edge P → ℝ} (hl : ∀ e, 1 < Real.cosh (L e))
    (hc : ∀ (t : T) (j k : Fin 6), 2 * Real.cosh (L (read P (t,j))) <
      1 + 3 * Real.cosh (L (read P (t,k))))
    {d : MetricSpace (Glued (gramOf_compatible (edgeMap P) _ hl))}
    {p : wallRegion n → Glued (gramOf_compatible (edgeMap P) _ hl)}
    (g : Chamber (gramOf_compatible (edgeMap P) _ hl) d n p) :
    Decomposes n g.hn g.tile :=
  g.decomposition (positive_lengths P hl hc)

end CFMPA.Kojima
