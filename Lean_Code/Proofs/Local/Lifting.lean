import Lean_Code.Proofs.Local.Canonical
import Lean_Code.Proofs.Descent.Deck

/-! R2 §12. Projection interface for a wall model of the base gluing.
The metric only needs the local radial data of immersed pieces. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
variable {T I J : Type} {P : Pairing T} {A : T → Realization.Gram}

structure Projection (c : Compatible P A) (d : MetricSpace (Glued c))
    {n : I → V4} (hn : WallNormals n) (t : J → Tile n) (base : J → T)
    (π : wallRegion n → Glued c) : Prop where
  cover : IsCoveringMap π
  onto : Function.Surjective π
  radial : letI := d
           ∀ x : wallRegion n, ∀ᶠ y in 𝓝 x,
             Real.cosh (dist (π x) (π y)) = -lorentz x.val.val y.val.val
  marked : ∀ j (u : Piece (t j).A) (v : Piece (A (base j))), u.val = v.val →
    π ⟨_,(t j).mem hn u⟩ = point c (base j) v

structure Model (c : Compatible P A) (d : MetricSpace (Glued c)) where
  I : Type
  J : Type
  n : I → V4
  hn : WallNormals n
  t : J → Tile n
  base : J → T
  eq : ∀ j, (t j).A = A (base j)
  ord : ∀ j, Ordinary (t j).A
  sep : SeparateTiles t
  decomp : Decomposes n hn t
  π : wallRegion n → Glued c
  proj : Projection c d hn t base π

end CFMPA.Kojima
