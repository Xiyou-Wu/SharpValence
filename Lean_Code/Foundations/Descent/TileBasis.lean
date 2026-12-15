import Lean_Code.Foundations.Descent.TileDeck
import Lean_Code.Foundations.Geometry.PieceChart

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization CFMP7.Frame
noncomputable section

variable {I J : Type} {n : I → V4}

namespace Tile
variable (t : Tile n)

theorem injective (ha : Ordinary t.A) : Function.Injective t.F := by
  let L := linear (slots t.A)
  have he : Function.Injective L := coords_injective (slots_pos _) ha
  have sur : Function.Surjective L := LinearMap.injective_iff_surjective.mp he
  intro x y h
  apply he
  apply lorentz_ext
  intro z
  obtain ⟨w,hw⟩ := sur z.val
  rw [← hw]
  change lorentz (coords _ _) (coords _ _) = lorentz (coords _ _) (coords _ _)
  rw [coords_form ha,coords_form ha,← t.gram,← t.gram,h]

def basis (ha : Ordinary t.A) : Vec ≃ₗ[ℝ] V4 :=
  LinearEquiv.ofBijective t.F ⟨t.injective ha,LinearMap.injective_iff_surjective.mp (t.injective ha)⟩

abbrev coord (ha : Ordinary t.A) := (t.basis ha).symm

theorem coord_point (ha : Ordinary t.A) (hn : WallNormals n) (x : Piece t.A) :
    t.coord ha (t.point hn x).val = Realization.normalize t.A x.val :=
  (t.basis ha).symm_apply_apply _

theorem mem_range (ha : Ordinary t.A) (hn : WallNormals n) {x : H}
    (hx : x ∈ wallRegion n) :
    x ∈ Set.range (t.point hn) ↔ ∀ i, 0 ≤ t.coord ha x.val i := by
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [t.coord_point]
    exact mul_nonneg (scale_pos y.property).le (y.property.nonneg i)
  · intro h
    let u := t.coord ha x.val
    have hu : t.F u = x.val := (t.basis ha).apply_symm_apply _
    have hf : form t.A u u = -1 := by rw [← t.gram,hu,x.property.1]
    have hr (i : Idx) : row t.A u i ≤ 0 := by
      rw [← t.cut,hu,lorentz_swap];exact hx _
    obtain ⟨y,hy⟩ := unproject u hf h hr
    exact ⟨y,Subtype.ext ((congrArg t.F hy).trans hu)⟩

theorem expansion (x : Vec) : t.F x = ∑ i, x i • n (t.label i) := by
  have eq : x = ∑ i, x i • (Pi.single i (1:ℝ) : Vec) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [eq,map_sum]
  simp only [map_smul,t.col]

theorem coord_expansion (ha : Ordinary t.A) (z : V4) :
    z = ∑ i, (t.coord ha z i) • n (t.label i) :=
  ((t.basis ha).apply_symm_apply z).symm.trans (t.expansion _)

theorem coord_col (ha : Ordinary t.A) (i : Idx) :
    t.coord ha (n (t.label i)) = Pi.single i 1 := by
  rw [t.col];exact (t.basis ha).symm_apply_apply _

end Tile

def PairedTiles (t : J → Tile n) : Prop :=
  ∀ j i, ∃ (k : J) (σ : Equiv.Perm Idx), j ≠ k ∧
    ∀ l, l ≠ i → (t k).label (σ l) = (t j).label l

def SeparateTiles (t : J → Tile n) : Prop :=
  ∀ j k, j ≠ k → ∀ v w : Vec, (∀ i, 0 < v i) → (∀ i, 0 < w i) →
    (t j).F v ≠ (t k).F w

def Across (t : J → Tile n) (ha : ∀ j, Ordinary (t j).A) : Prop :=
  ∀ j i, ∃ (k : J) (σ : Equiv.Perm Idx), (∀ l, l ≠ i → (t k).label (σ l) = (t j).label l) ∧
    (t j).coord (ha j) (n ((t k).label (σ i))) i < 0

end
end CFMP7.Descent.Rigidity
