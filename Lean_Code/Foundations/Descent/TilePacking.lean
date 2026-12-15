import Lean_Code.Foundations.Descent.TileCover

namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity Realization
noncomputable section
variable {T U E Γ : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {l : E → ℝ}

/-- The input involves only labels and vectors. Positive cones must
have disjoint interiors, and each triple used by a tile must occur in
another tile. No covering assertion or point identification is assumed. -/
theorem pairs_of_packing (h7 : Seven P) (hl : m.LimitData l)
    (h : ∀ a e, ∃ (I J : Type) (n : I → V4) (t : J → Tile n) (u : J → U)
      (p : Equiv.Perm J) (q : Equiv.Perm I) (j : J) (r s : Idx), r ≠ s ∧
      (∀ k, Frame.slots (t k).A = Limits.X l ∘ m.slot (u k)) ∧
      m.slot (u j) (Glue.index r s) = e ∧ m.slot (u (p j)) (Glue.index r s) = m.act a e ∧
      WallNormals n ∧ PairedTiles t ∧ SeparateTiles t ∧
      (∀ k i, (t (p k)).label i = q ((t k).label i))) :
    m.PairDevelopment l := by
  obtain ⟨b,hb,_,hB⟩ := compact_lift_shapes h7 hl
  apply pairs_of_tiles h7 hl
  intro a e
  obtain ⟨I,J,n,t,u,p,q,j,r,s,ne,read,hr,hr',hn,pair,sep,hq⟩ := h a e
  letI : Nonempty J := ⟨j⟩
  have hs (k : J) : Frame.slots (t k).A ∈ Frame.shapeSet b := by
    rw [read]; exact (hB _).1
  have ha (k : J) : Ordinary (t k).A := ordinary_of_shape (hs k)
  have lf := tile_locallyFinite hn t sep.distinct (sub_pos.mpr hb)
    (fun k => bounded_of_shape (hs k))
  let d : Tiling n J := ⟨hn,t,sep.distinct,cover_tiles (across_of_paired ha pair sep) hn lf⟩
  exact ⟨I,J,n,d,u,p,q,j,r,s,ne,read,hr,hr',d.preserves_of_paired p q ha pair sep lf hq,hq⟩

end
end CFMP7.Assembly.Lifts
