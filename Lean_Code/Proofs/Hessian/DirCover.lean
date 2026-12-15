import Lean_Code.Proofs.Hessian.DirPoly
import Mathlib.Topology.Covering.Basic

/-! Compact cosh disks and uniqueness on free orbits transfer compactness
and discreteness from a covering to the action defining the Dirichlet cell. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Topology Filter

variable {Γ Y : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y]

omit [CompactSpace Y] [T2Space Y] in
theorem cover_closed {f : H → Y} (hf : IsCoveringMap f) : IsClosed (range f) := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨_,U,hu,ho,_,φ,_⟩ := hf y
  refine ⟨U,?_,ho,hu⟩
  rintro _ hx ⟨z,rfl⟩
  let w := (φ ⟨z,hx⟩).2
  exact hy ⟨w.val,w.property⟩

theorem action_of_cover (p : XY → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w)
    (iso : ∀ (γ : Γ) (z w : H), D (γ • z) (γ • w) = D z w)
    (free : ∀ (γ : Γ) (z : H), γ • z = z → γ = 1) : Action Γ := by
  let f := fun x : H => p x.val
  refine ⟨iso,free,?_,?_⟩
  · intro z r
    have hc : IsClosed (f ⁻¹' {f z}) := isClosed_singleton.preimage hp.continuous
    have hd : IsDiscrete (f ⁻¹' {f z}) :=
      isDiscrete_iff_discreteTopology.mpr (hp (f z)).discreteTopology_fiber
    have ht := ((D_compact z r).inter_right hc).finite (hd.mono inter_subset_right)
    refine Set.Finite.of_finite_image (f := fun γ : Γ => γ • z) (ht.subset ?_) ?_
    · rintro _ ⟨γ,hγ,rfl⟩
      exact ⟨by rw [mem_setOf_eq,D_symm];exact hγ, ((group _ _).mpr ⟨γ,rfl⟩).symm⟩
    intro γ _ γ' _ he
    change γ • z = γ' • z at he
    have hu : γ'⁻¹ * γ = 1 := free _ z (by rw [mul_smul,he,inv_smul_smul])
    exact (inv_mul_eq_one.mp hu).symm
  let o : H := ⟨(0,1),zero_lt_one⟩
  let U := fun r : ℝ => f '' {z : H | D z o < r}
  have ho : ∀ r, IsOpen (U r) := fun r => hp.isOpenMap _ (isOpen_lt (D_cont _) continuous_const)
  have he : range f ⊆ ⋃ r, U r := by
    rintro _ ⟨z,rfl⟩
    exact mem_iUnion.mpr ⟨D z o + 1,z,show D z o < D z o + 1 by linarith,rfl⟩
  have hm : Monotone U := fun _ _ h => image_mono (fun _ hx => lt_of_lt_of_le hx h)
  obtain ⟨r,hr⟩ := (cover_closed hp).isCompact.elim_directed_cover U ho he hm.directed_le
  refine ⟨_,D_compact o r,fun z => ?_⟩
  obtain ⟨x,hx,hxz⟩ := hr ⟨z,rfl⟩
  obtain ⟨γ,rfl⟩ := (group z x).mp hxz.symm
  exact ⟨γ,(show D (γ • z) o < r from hx).le⟩

end CFMPA.Dir
