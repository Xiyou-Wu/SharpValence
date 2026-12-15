import Lean_Code.Proofs.Sharp.Paving
import Lean_Code.Proofs.Volume.Fan

/-! Mapping the finite Dirichlet star to the upper half-plane. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Filter Topology
open scoped Classical
variable {Γ : Type} [Group Γ] [MulAction Γ H] {o : H}

def sectorOf (a : Paving Γ o) (i : Edge Γ o) :=
  fan (liftK o) (liftK (a.a i)) (liftK (a.b i))

theorem sector_subset (a : Paving Γ o) (i : Edge Γ o) :
    sectorOf a i ⊆ liftK '' cell Γ o := by
  rw [a.cover]
  exact subset_iUnion _ i

theorem sector_corners (h : Action Γ) (a : Paving Γ o) (i : Edge Γ o)
    (z : H) (hz : liftK z ∈ sectorOf a i) (hv : vertex Γ o z) :
    z = a.a i ∨ z = a.b i := by
  have hv' := hv
  obtain ⟨g,_,hg,_,_,hf,_⟩ := hv'
  obtain ⟨_,hx,hy,_⟩ := a.endpoint i
  have H := fan_tie ((bisect_lt _ _ _).mpr (center_inCell h o g hg))
    ((bisect_le _ _ _).mpr (hx.1 g)) ((bisect_le _ _ _).mpr (hy.1 g))
    ((bisect_eq _ _ _).mpr hx.2) ((bisect_eq _ _ _).mpr hy.2) hz ((bisect_eq _ _ _).mpr hf.2)
  exact a.corners i z ⟨hf.1,(bisect_eq _ _ _).mp H⟩ hv

structure Tiles (Γ : Type) [Group Γ] [MulAction Γ H] (o : H) where
  t : Edge Γ o → Triangle
  inside : ∀ i z, z.val ∈ (t i).points → z ∈ cell Γ o
  cover : ∀ z ∈ cell Γ o, ∃ i, z.val ∈ (t i).points
  disjoint : ∀ i j z, z ∈ interior (t i).points → z ∈ interior (t j).points → i = j
  strict : ∀ i (z : H), z.val ∈ interior (t i).points → inCell Γ o z
  corner : ∀ i k, (t i).vertex k = o ∨ vertex Γ o ((t i).vertex k)
  occur : ∀ i z, z.val ∈ (t i).points → (z = o ∨ vertex Γ o z) → ∃ k, (t i).vertex k = z

theorem make_tiles (h : Action Γ) (o : H) : Nonempty (Tiles Γ o) := by
  obtain ⟨a⟩ := paving h o
  have H (i : Edge Γ o) : ∃ t : Triangle, ∃ e : Equiv.Perm (Fin 3),
      t.points = {z | 0 < z.2 ∧ K z ∈ sectorOf a i} ∧
      (∀ k, t.vertex (e k) = ![o,a.a i,a.b i] k) := by
    obtain ⟨ne,hx,hy,_⟩ := a.endpoint i
    exact fan_triangle ![o,a.a i,a.b i] (fan_nondegenerate (liftK_inj.ne ne)
      ((bisect_lt _ _ _).mpr (center_inCell h o _ i.property.1))
      ((bisect_eq _ _ _).mpr hx.2) ((bisect_eq _ _ _).mpr hy.2))
  choose t e ht he using H
  have mem (i : Edge Γ o) (z : H) : z.val ∈ (t i).points ↔ liftK z ∈ sectorOf a i := by
    rw [ht]
    exact ⟨fun h => h.2,fun h => ⟨z.property,h⟩⟩
  have ht' (i : Edge Γ o) (z : XY) (hz : z ∈ interior (t i).points) :
      K z ∈ interior (sectorOf a i) :=
    K_interior ((t i).positive (interior_subset hz)) _ (by rwa [← ht])
  refine ⟨⟨t,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i z hz
    obtain ⟨w,hw,heq⟩ := sector_subset a i ((mem i z).mp hz)
    exact liftK_inj heq ▸ hw
  · intro z hz
    have H : liftK z ∈ liftK '' cell Γ o := ⟨_,hz,rfl⟩
    rw [a.cover] at H
    obtain ⟨i,hi⟩ := mem_iUnion.mp H
    exact ⟨i,(mem i z).mpr hi⟩
  · intro i j z hi hj
    exact by_contra fun ne => disjoint_left.mp (a.sep i j ne) (ht' _ _ hi) (ht' _ _ hj)
  · intro i z hz g hg
    apply (bisect_lt _ _ _).mp
    refine interior_strict ((bisect_lt _ _ _).mpr (center_inCell h o _ hg)) ?_
    have hs : liftK '' cell Γ o ⊆ {x | bisect o (g • o) x ≤ 0} := by
      rintro _ ⟨u,hu,rfl⟩
      exact (bisect_le _ _ _).mpr (hu g)
    exact interior_mono ((sector_subset a i).trans hs) (ht' i _ hz)
  · intro i k
    obtain ⟨k,rfl⟩ := (e i).surjective k
    rw [he]
    fin_cases k
    · exact .inl rfl
    · exact .inr (a.endpoint i).2.2.2.1
    exact .inr (a.endpoint i).2.2.2.2
  · intro i z hz h'
    rcases h' with rfl|hv
    · exact ⟨e i 0,he i 0⟩
    rcases sector_corners h a i _ ((mem i z).mp hz) hv with rfl|rfl
    · exact ⟨e i 1,he i 1⟩
    exact ⟨e i 2,he i 2⟩

end CFMPA.Dir
