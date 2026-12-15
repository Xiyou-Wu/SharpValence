import Lean_Code.Proofs.Global.Shell
import Lean_Code.Proofs.Hessian.Height

/-! Simultaneous hits of the moving wall and either end of the
barycentric line occur only on a null subset of the base. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian Set Filter Topology MeasureTheory
open scoped Classical

theorem move_ae (x : Six) (hx : x ∈ domain) (v : Six) (k : Idx) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict base), moveH x v k 0 y ≠ 0 ∧ moveH x v k 0 y ≠ roof y := by
  let A := shape x hx.1
  let i := coordinate k
  have he : lengthGram x k = A.g k := congrFun (lengthGram_shape x hx.1) k
  have hn : grad (normal A (.inr k)) i ≠ 0 := by
    change grad (A.g k) i ≠ 0
    rw [← he]
    exact move_ne x k
  apply ae_restrict_of_ae
  filter_upwards [unique_hit A i] with y hy
  have h (j : Idx) : point (graph (A.g k) i y) j ≠ 0 := by
    have hu := hy (.inr k) (.inl j) (by simp) hn
    rw [level_side,neg_ne_zero] at hu
    exact hu
  simp only [moveH,zero_smul,add_zero,he]
  have h0 := h i.succ
  rw [point_succ,graph,line_i] at h0
  refine ⟨h0,?_⟩
  have h1 := h 0
  rw [point_zero,graph,Fin.sum_univ_succAbove _ i] at h1
  simp only [line_i,line_other] at h1
  change height (A.g k) i y ≠ 1 - ∑ j, y j
  intro hit
  apply h1
  linarith

theorem hit_iff (A : Realization.Gram) (k : Idx) (y : Slice) :
    graph (A.g k) (coordinate k) y ∈ region A ↔
      y ∈ base ∧ height (A.g k) (coordinate k) y ∈ Icc 0 (roof y) := by
  rw [← line_simplex]
  refine ⟨fun h => h.nonneg,fun hp => ?_⟩
  have hn := (mul_ne_zero_iff.mp (cut_sign A k).ne').2
  have hz : row A (point (graph (A.g k) (coordinate k) y)) k = 0 := level_graph hn y
  refine ⟨hp,point_total _,fun j => ?_⟩
  rcases eq_or_ne k j with rfl|ne
  · exact hz.le
  exact (hit_once A hp k j ne hz.ge).le

end CFMPA.Density.Flux
