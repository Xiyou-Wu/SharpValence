import Lean_Code.Foundations.Descent.TileBasis

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization CFMP7.Kernel
noncomputable section

variable {I J : Type} {n : I → V4}

theorem SeparateTiles.distinct {t : J → Tile n} (sep : SeparateTiles t) :
    Function.Injective (fun j => (t j).label) := by
  intro j k e
  by_contra ne
  apply sep _ _ ne (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
  rw [Tile.expansion,Tile.expansion,show (t j).label = _ from e]

namespace Tile

theorem point_injective (t : Tile n) (ha : Ordinary t.A) (hn : WallNormals n) :
    Function.Injective (t.point hn) := by
  intro x y he
  have hh := t.dist_point hn x y
  rw [he,t.dist_point,Hyperbolic.distance_self y.property] at hh
  exact Subtype.ext (Classical.byContradiction fun ne => (Hyperbolic.distance_pos ha
    x.property y.property ne).ne hh)

variable {a b c d : Tile n} {i : Idx} {σ : Equiv.Perm Idx}

theorem matchesShared (shared : ∀ l, l ≠ i → b.label (σ l) = a.label l) :
    Matches a.A b.A i σ := by
  intro j k hj hk
  rw [← a.product,← b.product,shared j hj,shared k hk]

theorem seam (hn : WallNormals n) (shared : ∀ l, l ≠ i → b.label (σ l) = a.label l)
    (x : Piece a.A) (y : Piece b.A) (hi : x.val i = 0) (e : y.val = move σ x.val) :
    b.point hn y = a.point hn x := by
  apply Subtype.ext
  change b.F _ = a.F _
  rw [b.expansion,a.expansion,← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Realization.normalize,e,(matchesShared shared).form_move hi hi,scale,move_at]
  by_cases ne : j = i
  · simp [ne,hi]
  rw [shared _ ne]

theorem transfer (hn : WallNormals n)
    (h : ∀ l, l ≠ i → b.label (σ l) = a.label l)
    (h' : ∀ l, l ≠ i → d.label (σ l) = c.label l)
    (x : Piece a.A) (hi : x.val i = 0) :
    ∃ y : Piece b.A, b.point hn y = a.point hn x ∧
      d.point hn (blockHomeomorph b.A d.A y) = c.point hn (blockHomeomorph a.A c.A x) := by
  let y : Piece b.A := ⟨move σ x.val,((matchesShared h).maps_face x.property hi).1⟩
  exact ⟨y,seam hn h x y hi rfl,seam hn h' _ _ (change_zero c.A x.property hi)
    (change_move (matchesShared h) (matchesShared h') x.property hi)⟩

end Tile
end
end CFMP7.Descent.Rigidity
