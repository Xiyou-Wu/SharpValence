import Lean_Code.Proofs.Local.Lifting

/-! Locally finite wall tilings without the tilt criterion. -/
noncomputable section
namespace CFMPA.Family.Weak
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
variable {T : Type} {P : Pairing T} {A : T → Realization.Gram}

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
  cover : ∀ x ∈ wallRegion n, ∃ j y, (t j).point hn y = x
  finite : LocallyFinite (fun j => Set.range ((t j).point hn))
  π : wallRegion n → Glued c
  proj : Kojima.Projection c d hn t base π

end CFMPA.Family.Weak
