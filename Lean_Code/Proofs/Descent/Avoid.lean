import Lean_Code.Proofs.Global.Packing
import Lean_Code.Proofs.Descent.Null

/-! Null exceptional sets in affine hyperplane coordinates, including
preimages of degenerate straight simplices in the target. -/
noncomputable section
namespace CFMPA.Density.Transport
open CFMP7 CFMP7.Realization Filter MeasureTheory
open CFMP7.Spec (V4)

private theorem ae_avoid_raw (W : Submodule ℝ Vec) (hw : ∃ i : Idx, Pi.single i 1 ∉ W) :
    ∀ᵐ p : Param, point p ∉ W := by
  let s : AffineSubspace ℝ Param := {
    carrier := {p | point p ∈ W}
    smul_vsub_vadd_mem := by
      intro c x y z hx hy hz
      have ha : point (c • (x-y)+z) = c • (point x - point y) + point z := by
        ext i
        fin_cases i <;> simp [point]; ring
      change point (c • (x-y)+z) ∈ W
      rw [ha]
      exact W.add_mem (W.smul_mem c (W.sub_mem hx hy)) hz }
  obtain ⟨i,hi⟩ := hw
  obtain ⟨p,hp⟩ := Flux.point_onto (x := Pi.single i 1) (by simp)
  have hne : s ≠ ⊤ := by
    intro he
    have hm : p ∈ s := by rw [he]; trivial
    exact hi (hp ▸ (show point p ∈ W from hm))
  exact ae_iff.mpr (by simpa using Measure.addHaar_affineSubspace MeasureTheory.volume _ hne)

theorem ae_avoid (F : Vec →ₗ[ℝ] V4) (hF : Function.Surjective F)
    (W : Submodule ℝ V4) (hW : W ≠ ⊤) : ∀ᵐ p : Param, F (point p) ∉ W := by
  apply ae_avoid_raw (W.comap F)
  by_contra! h
  apply hW
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := hF z
  have he : x = ∑ i, x i • (Pi.single i (1:ℝ) : Vec) := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  exact W.sum_mem fun i _ => by rw [map_smul]; exact W.smul_mem _ (h i)

theorem ae_lateral : ∀ᵐ p : Param, ∀ i, point p i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  apply ae_avoid_raw (LinearMap.ker (LinearMap.proj i : Vec →ₗ[ℝ] ℝ))
  exact ⟨i,by simp⟩

theorem ae_rim (A : Realization.Gram) : ∀ᵐ p : Param, ∀ i, row A (point p) i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  let f : Vec →ₗ[ℝ] ℝ := {
    toFun := fun x => row A x i
    map_add' := by simp [row,add_mul,Finset.sum_add_distrib]
    map_smul' := by simp [row,mul_assoc,Finset.mul_sum] }
  apply ae_avoid_raw (LinearMap.ker f)
  exact ⟨i,by simp [f,row,Pi.single_apply,A.diag]⟩

end CFMPA.Density.Transport
