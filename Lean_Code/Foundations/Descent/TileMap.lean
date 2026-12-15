import Lean_Code.Foundations.Descent.TileFinite

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization CFMP7.Kernel
noncomputable section

variable {I J : Type} {n : I → V4}

structure Tiling {I : Type} (n : I → V4) (J : Type) where
  normals : WallNormals n
  tile : J → Tile n
  distinct : Function.Injective (fun j => (tile j).label)
  cover : ∀ y ∈ wallRegion n, ∃ j x, (tile j).point normals x = y

namespace Tiling

variable (d : Tiling n J) (p : Equiv.Perm J)

abbrev src (j : J) := (d.tile j).point d.normals
abbrev move (j : J) := blockHomeomorph (d.tile j).A (d.tile (p j)).A
abbrev tgt (j : J) (x : Piece (d.tile j).A) := d.src (p j) (d.move p j x)

def Preserves (d : Tiling n J) (p : Equiv.Perm J) : Prop :=
  ∀ j k x y, d.src j x = d.src k y ↔ d.tgt p j x = d.tgt p k y

theorem cover_target (y : H) (hy : y ∈ wallRegion n) :
    ∃ j x, d.tgt p j x = y := by
  obtain ⟨k,z,hz⟩ := d.cover y hy
  obtain ⟨j,rfl⟩ := p.surjective k
  obtain ⟨x,rfl⟩ := (d.move p j).surjective z
  exact ⟨j,x,hz⟩

private theorem factor {X : J → Type} (s t : (j : J) → X j → H)
    (h : ∀ j k x y, s j x = s k y → t j x = t k y) :
    ∃ f : H → H, ∀ j x, f (s j x) = t j x := by
  have hh (z : H) : ∃ w, ∀ j x, s j x = z → w = t j x := by
    by_cases hz : ∃ j x, s j x = z
    · obtain ⟨j,x,rfl⟩ := hz
      exact ⟨t j x,fun k y he => h _ _ _ _ he.symm⟩
    exact ⟨z,fun j x he => (hz ⟨j,x,he⟩).elim⟩
  choose f hf using hh
  exact ⟨f,fun j x => hf _ j x rfl⟩

theorem maps (hp : d.Preserves p) :
    ∃ f g : H → H, (∀ j x, f (d.src j x) = d.tgt p j x) ∧
      (∀ j x, g (d.tgt p j x) = d.src j x) ∧
      f '' wallRegion n = wallRegion n ∧ Set.LeftInvOn g f (wallRegion n) := by
  obtain ⟨f,hf⟩ := factor d.src (d.tgt p) (fun _ _ _ _ => (hp _ _ _ _).mp)
  obtain ⟨g,hg⟩ := factor (d.tgt p) d.src (fun _ _ _ _ => (hp _ _ _ _).mpr)
  refine ⟨f,g,hf,hg,Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,x,rfl⟩ := d.cover z hz
    rw [hf]
    exact (d.tile _).mem d.normals _
  · intro y hy
    obtain ⟨j,x,rfl⟩ := d.cover_target p y hy
    exact ⟨d.src j x,(d.tile _).mem d.normals _,hf _ _⟩
  · intro z hz
    obtain ⟨j,x,rfl⟩ := d.cover z hz
    rw [hf,hg]

theorem map_planes (q : Equiv.Perm I)
    (hq : ∀ j i, (d.tile (p j)).label i = q ((d.tile j).label i))
    {f : H → H} (hf : ∀ j x, f (d.src j x) = d.tgt p j x) (i : I) :
    f '' plane (n i) = plane (n (q i)) := by
  have he (j) (x : Piece (d.tile j).A) :
      d.tgt p j x ∈ plane (n (q i)) ↔ d.src j x ∈ plane (n i) := by
    rw [Tile.mem_plane,Tile.mem_plane]
    simp only [hq,Equiv.apply_eq_iff_eq]
    exact exists_congr fun j' => and_congr_right (fun _ =>
      change_cut_iff (i := j') (d.tile (p j)).A x.property)
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,x,rfl⟩ := d.cover z (d.normals.boundary.2 i hz)
    rw [hf]
    exact (he _ _).mpr hz
  · intro y hy
    obtain ⟨j,x,rfl⟩ := d.cover_target p y (d.normals.boundary.2 _ hy)
    exact ⟨_,(he j x).mp hy,hf j x⟩

end Tiling
end
end CFMP7.Descent.Rigidity
