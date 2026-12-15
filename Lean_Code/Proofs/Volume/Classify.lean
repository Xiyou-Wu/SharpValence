import Lean_Code.Proofs.Volume.Straight

/-! Each block has image in a genuine tile or in a proper linear
section and the boundary, with no injectivity restriction on labels. -/
noncomputable section
namespace CFMPA.Straight
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open scoped Classical

variable {I : Type} {n : I → V4} (hn : WallNormals n)
  (hlt : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1)
  (L : Idx → I) (f : Cell → wallRegion n)

theorem mix_column (i : Idx) : mixLinear n L (Pi.single i (1:ℝ)) = n (L i) := by
  change mix n L _ = _
  simp [mix,Pi.single_apply,ite_smul]

theorem inj_columns (ht : Submodule.span ℝ (Set.range (n ∘ L)) = ⊤)
    (A : Vec →ₗ[ℝ] V4) (hc : ∀ i : Idx, A (Pi.single i (1:ℝ)) = n (L i)) :
    Function.Injective A := by
  apply LinearMap.injective_iff_surjective.mpr
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← ht,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨_,hc i⟩

theorem classify :
    (∃ t : Tile n, Function.Injective t.F ∧
      ∀ x, (F hn hlt L f x).val ∈ Set.range (t.point hn)) ∨
    (∃ W : Submodule ℝ V4, W ≠ ⊤ ∧ ∀ x, (F hn hlt L f x).val.val ∈ W ∨
      ∃ i, (F hn hlt L f x).val ∈ plane (n i)) := by
  by_cases ht : Submodule.span ℝ (Set.range (n ∘ L)) = ⊤
  · have hi : Function.Injective L := by
      intro i j h
      have he := inj_columns L ht (mixLinear n L) (mix_column L)
        (show mixLinear n L (Pi.single i (1:ℝ)) = mixLinear n L (Pi.single j (1:ℝ)) by
          rw [mix_column,mix_column,h])
      by_contra hn
      simpa [Pi.single_apply,hn] using congrFun he i
    obtain ⟨t,hl,hh⟩ := tile hn hlt L f hi
    exact Or.inl ⟨t,inj_columns L ht t.F (fun i => by rw [← t.col,hl]),hh⟩
  exact Or.inr ⟨_,ht,span_or_wall hn hlt L f⟩

end CFMPA.Straight
