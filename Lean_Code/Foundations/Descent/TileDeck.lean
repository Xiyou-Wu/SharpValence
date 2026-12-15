import Lean_Code.Foundations.Descent.TileMap

namespace CFMP7.Descent.Rigidity.Tiling
open CFMP7.Spec CFMP7.Realization CFMP7.Kernel CFMP7.Frame CFMP7.Assembly
noncomputable section

variable {I J : Type} {n : I → V4} (d : Tiling n J) (p : Equiv.Perm J)

theorem bounds {b : ℝ} (hb : 1 < b) (hs : ∀ j, slots (d.tile j).A ∈ shapeSet b)
    {f g : H → H} (hf : ∀ j x, f (d.src j x) = d.tgt p j x)
    (hg : ∀ j x, g (d.tgt p j x) = d.src j x) :
    ∃ L, 1 ≤ L ∧ Lifts.BlockControl (wallRegion n) L f ∧ Lifts.BlockControl (wallRegion n) L g := by
  obtain ⟨L,hL,h⟩ := change_hyperbolic hb
  have lf := tile_locallyFinite d.normals d.tile d.distinct (sub_pos.mpr hb)
    (fun j => bounded_of_shape (hs j))
  have cov : wallRegion n ⊆ ⋃ j, Set.range (d.src j) := by
    intro z hz
    obtain ⟨j,x,rfl⟩ := d.cover z hz
    exact Set.mem_iUnion.mpr ⟨j,x,rfl⟩
  have cl (j : J) : IsClosed (Set.range (d.src j)) := (d.tile j).range_closed d.normals
  refine ⟨L,hL,⟨J,_,cov,lf,cl,?_⟩,⟨J,_,cov,lf,cl,?_⟩⟩
  · rintro j _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [hf,hf,Tile.dist_point,Tile.dist_point]
    exact h _ _ (hs j) (hs (p j)) _ _ x.property y.property
  · intro k
    obtain ⟨j,rfl⟩ := p.surjective k
    have hg' (x : Piece (d.tile (p j)).A) :
        g (d.src (p j) x) = d.src j ((d.move p j).symm x) := by
      obtain ⟨u,rfl⟩ := (d.move p j).surjective x
      rw [Homeomorph.symm_apply_apply]
      exact hg _ _
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [hg',hg',Tile.dist_point,Tile.dist_point]
    exact h _ _ (hs (p j)) (hs j) _ _ x.property y.property

end
end CFMP7.Descent.Rigidity.Tiling

namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity Realization
noncomputable section
variable {T U E Γ : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {l : E → ℝ}

/-- The remaining data require only a single compatible realization by
labelled walls with the correct point identifications. Comparison
constants, local finiteness, boundary action, and even the deck maps on
the ambient space are constructed, rather than assumed. -/
theorem pairs_of_tiles (h7 : Seven P) (hl : m.LimitData l)
    (h : ∀ a e, ∃ (I J : Type) (n : I → V4) (d : Tiling n J) (u : J → U)
      (p : Equiv.Perm J) (q : Equiv.Perm I) (j : J) (r s : Idx), r ≠ s ∧
      (∀ k, Frame.slots (d.tile k).A = Limits.X l ∘ m.slot (u k)) ∧
      m.slot (u j) (Glue.index r s) = e ∧ m.slot (u (p j)) (Glue.index r s) = m.act a e ∧
      d.Preserves p ∧ (∀ k i, (d.tile (p k)).label i = q ((d.tile k).label i))) :
    m.PairDevelopment l := by
  obtain ⟨b,hb,_,hB⟩ := compact_lift_shapes h7 hl
  apply pairs_of_blocks hl
  intro a e
  obtain ⟨I,J,n,d,u,p,q,j,r,s,ne,read,hr,hr',hp,hq⟩ := h a e
  have hs (k : J) : Frame.slots (d.tile k).A ∈ Frame.shapeSet b := by
    rw [read]; exact (hB _).1
  obtain ⟨f,g,hf,hg,onto,left⟩ := d.maps p hp
  obtain ⟨L,hL,bf,bg⟩ := d.bounds p hb hs hf hg
  let z (k : J) : Fin 2 → I := ![(d.tile k).label r,(d.tile k).label s]
  have readPair (k : J) : m.ReadsPair l n (m.slot (u k) (Glue.index r s)) (z k) :=
    ⟨u k,(d.tile k).A,(d.tile k).F,r,s,ne,rfl,read k,(d.tile k).gram,
      (d.tile k).col _,(d.tile k).col _⟩
  refine ⟨I,n,f,g,L,z j,z (p j),d.normals,?_,onto,left,hL,bf,bg,
    hr ▸ readPair j,hr' ▸ readPair (p j),?_⟩
  · intro y hy
    obtain ⟨k,x,rfl⟩ := d.cover y hy
    exact ⟨u k,_,x,_,_,read k,(d.tile k).gram,(d.tile k).col,rfl⟩
  · intro i
    rw [d.map_planes p q hq hf]
    have eq : q (z j i) = z (p j) i := by
      fin_cases i <;> simp [z,hq]
    rw [eq]

end
end CFMP7.Assembly.Lifts
