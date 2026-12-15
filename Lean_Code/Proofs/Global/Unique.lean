import Lean_Code.Proofs.Global.Reindex
import Lean_Code.Proofs.Bridge

noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Spec CFMP7.Realization
variable {T : Type} [Fintype T] {P : Pairing T}

theorem geometry_unique (hs : LocalStrict) {L K : Edge P → ℝ}
    (g : Geometry P L) (e : Equations P K) : L = K := by
  obtain ⟨hl, h, _⟩ := g
  exact unique_of_strict P hs hl e.1 h.angles fun i => (h.turns i).trans (e.2 i).symm

theorem closed_unique (hs : LocalStrict) {X Y : Edge P → ℝ}
    (hX : Closed P X) (hY : Closed P Y) : X = Y := by
  obtain ⟨L,hl,rfl⟩ := length_coordinates P hX.pos
  obtain ⟨K,hk,rfl⟩ := length_coordinates P hY.pos
  have h := unique_of_strict P hs hl hk hX.angles
    fun i => (hX.turns i).trans (hY.turns i).symm
  rw [h]

end CFMPA.Global
