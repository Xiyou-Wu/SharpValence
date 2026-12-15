import Lean_Code.Foundations.Geometry.DevelopPair

noncomputable section
namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity Realization

variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {lengths : E → ℝ}

def DeckDevelopment (m : Lifts P U E Γ) (lengths : E → ℝ) : Prop :=
  ∀ move edge, ∃ (I : Type) (normal : I → V4) (perm : Equiv.Perm I) (pair : Fin 2 → I)
    (map : H → H) (bound : ℝ), WallNormals normal ∧ m.Covers lengths (wallRegion normal) normal ∧
    map '' wallRegion normal = wallRegion normal ∧ 1 ≤ bound ∧
    LipschitzBounds hypDist (wallRegion normal) map bound ∧
    (∀ index, map '' plane (normal index) = plane (normal (perm index))) ∧
    m.ReadsPair lengths normal edge pair ∧ m.ReadsPair lengths (normal ∘ perm) (m.act move edge) pair

theorem DeckDevelopment.pairs (deck : m.DeckDevelopment lengths) (limit : m.LimitData lengths) :
    m.PairDevelopment lengths := by
  apply pairs_of_walls limit
  intro move edge
  obtain ⟨I,normal,perm,pair,map,bound,hn,cover,onto,lower,lips,images,src,dst⟩ := deck move edge
  exact ⟨I,normal,map,bound,pair,perm ∘ pair,hn,cover,onto,lower,lips,src,dst,fun index => images _⟩

variable [Nonempty T]

theorem deck_of_packing (seven : Seven P) (limit : m.LimitData lengths)
    (pack : ∀ move edge, ∃ (I J : Type) (normal : I → V4) (tile : J → Tile normal) (name : J → U)
      (send : Equiv.Perm J) (perm : Equiv.Perm I) (cell : J) (first last : Idx), first ≠ last ∧
      (∀ other, Frame.slots (tile other).A = Limits.X lengths ∘ m.slot (name other)) ∧
      m.slot (name cell) (Glue.index first last) = edge ∧
      m.slot (name (send cell)) (Glue.index first last) = m.act move edge ∧
      WallNormals normal ∧ PairedTiles tile ∧ SeparateTiles tile ∧
      (∀ other index, (tile (send other)).label index = perm ((tile other).label index))) :
    m.DeckDevelopment lengths := by
  obtain ⟨radius,greater,_,shapes⟩ := compact_lift_shapes seven limit
  intro move edge
  obtain ⟨I,J,normal,tile,name,send,perm,cell,first,last,ne,read,src,dst,hn,paired,sep,labels⟩ :=
    pack move edge
  letI : Nonempty J := ⟨cell⟩
  have shape (other : J) : Frame.slots (tile other).A ∈ Frame.shapeSet radius := by
    rw [read]; exact (shapes _).1
  have ordinary (other : J) := ordinary_of_shape (shape other)
  have finite := tile_locallyFinite hn tile sep.distinct (sub_pos.mpr greater)
    (fun other => bounded_of_shape (shape other))
  let tiling : Tiling normal J :=
    ⟨hn,tile,sep.distinct,cover_tiles (across_of_paired ordinary paired sep) hn finite⟩
  have compatible := tiling.preserves_of_paired send perm ordinary paired sep finite labels
  obtain ⟨map,inv,forward,back,onto,left⟩ := tiling.maps send compatible
  obtain ⟨bound,lower,bf,bg⟩ := tiling.bounds send greater shape forward back
  have maps := Set.image_subset_iff.mp onto.subset
  let pair : Fin 2 → I := ![(tile cell).label first,(tile cell).label last]
  refine ⟨I,normal,perm,pair,map,bound,hn,?_,onto,lower,
    lipschitz_of_local lower maps left bf.local bg.local,tiling.map_planes send perm labels forward,?_,?_⟩
  · intro point inside
    obtain ⟨other,coord,rfl⟩ := tiling.cover point inside
    exact ⟨name other,_,coord,_,_,read other,(tile other).gram,(tile other).col,rfl⟩
  · exact ⟨name cell,(tile cell).A,(tile cell).F,first,last,ne,src,read cell,(tile cell).gram,
      (tile cell).col _,(tile cell).col _⟩
  · refine ⟨name (send cell),(tile (send cell)).A,(tile (send cell)).F,first,last,ne,dst,
      read _,(tile _).gram,?_,?_⟩
    · rw [← (tile (send cell)).col first,labels]; rfl
    · rw [← (tile (send cell)).col last,labels]; rfl

end CFMP7.Assembly.Lifts
