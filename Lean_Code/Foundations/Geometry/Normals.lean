import Lean_Code.Foundations.Geometry.Frame
import Mathlib.LinearAlgebra.StdBasis

/-! R1 §6. All four columns converge simultaneously as a single point
    of (ℝ⁴)⁴, and their limit has the required signed Gram matrix. -/
noncomputable section
namespace CFMP7.Frame
open Realization Spec Gram Real Filter
open scoped Topology

def columns (q : Readout) (i : Idx) : V4 := coords q (Pi.single i 1)

theorem columns_independent {q : Readout} (hq : ∀ i, 1 < q i) (hΔ : 0 < Δ q) :
    LinearIndependent ℝ (columns q) :=
  (Pi.linearIndependent_single_one Idx ℝ).map' (linear q)
    (LinearMap.ker_eq_bot.mpr (coords_injective hq hΔ))

theorem columns_gram {A : Realization.Gram} (h : Ordinary A) (i j : Idx) :
    lorentz (columns (slots A) i) (columns (slots A) j) = A.g i j := by
  rw [columns,columns,coords_form h]
  simp [form,row,Pi.single_apply,ite_mul]

theorem cut_eq {A : Realization.Gram} (h : Ordinary A) (i : Idx) (x : Piece A) :
    lorentz (columns (slots A) i) (embed A x) =
      (Real.sqrt (-form A x.val x.val))⁻¹ * row A x.val i := by
  rw [columns, embed, coords_form h]
  simp [form, Pi.single_apply, ite_mul, Realization.normalize, row_scale]

theorem columns_continuous {q : Readout} (hq : ∀ i, 1 < q i) :
    ContinuousAt columns q := by
  have hs := S_pos (hq 0)
  have hd := D_pos hq
  have hs' := (Real.sqrt_pos.mpr hs).ne'
  have hd' := (Real.sqrt_pos.mpr (mul_pos hs hd)).ne'
  have hS : Continuous S := by unfold S; fun_prop
  have hD : Continuous D := by unfold D face; fun_prop
  have hP : Continuous P := by unfold P num; fun_prop
  have hΔ : Continuous Δ := by unfold Δ delta; fun_prop
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases j <;> simp [columns,coords] <;> fun_prop (disch := first | exact hs' | exact hd' | exact hd.ne')

def shapeSet (m : ℝ) : Set Readout :=
  Set.Icc (fun _ => m) (fun _ => 32) ∩ {q | 1/3000 ≤ Δ q}

theorem shapeSet_compact (m : ℝ) : IsCompact (shapeSet m) := by
  have hc : Continuous Δ := by unfold Δ delta; fun_prop
  exact isCompact_Icc.inter_right (isClosed_le continuous_const hc)

theorem compact_columns {m : ℝ} (hm : 1 < m) :
    IsCompact (columns '' shapeSet m) :=
  (shapeSet_compact m).image_of_continuousOn (fun _ h =>
    (columns_continuous (fun i => hm.trans_le (h.1.1 i))).continuousWithinAt)

theorem columns_limit {I : Type} {L : ℕ → I → ℝ} {l : I → ℝ}
    (hl : Tendsto L atTop (𝓝 l)) (hp : ∀ e, 0 < l e) (s : Fin 6 → I)
    (hΔ : 1/3000 ≤ Limits.Δ l s) :
    Tendsto (fun n => columns (Limits.X (L n) ∘ s)) atTop (𝓝 (columns (Limits.X l ∘ s))) ∧
    LinearIndependent ℝ (columns (Limits.X l ∘ s)) := by
  have hq : ∀ i, 1 < (Limits.X l ∘ s) i := fun i => Gram.cosh_gt_one (hp (s i))
  have hs : Continuous (fun t => Limits.X t ∘ s) := by
    unfold Limits.X
    fun_prop
  exact ⟨(columns_continuous hq).tendsto.comp (hs.continuousAt.tendsto.comp hl),
    columns_independent hq (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3000) hΔ)⟩

end CFMP7.Frame

