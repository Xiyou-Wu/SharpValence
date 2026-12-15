import Lean_Code.Proofs.Global.Density
import Lean_Code.Proofs.Global.Normalization

/-! Block integration for the exact marked triangulation. No volume is
inferred from a cover bound or from the dual function. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Global CFMPA.Hessian Set Real MeasureTheory
open scoped Classical Topology

theorem region_nhds (A : Realization.Gram) :
    region A ∈ 𝓝 (fun _ : Fin 3 => (1:ℝ)/4) := by
  let center : Param := fun _ => 1/4
  have hc : point center = (fun _ => 1/4) := by ext i; fin_cases i <;> norm_num [point,center]
  let S := {p : Param | ∀ i, 0 < point p i ∧ row A (point p) i < 0}
  have ho : IsOpen S := by
    simp only [S,setOf_forall,setOf_and]
    apply isOpen_iInter_of_finite
    intro i
    refine (isOpen_lt continuous_const ((continuous_apply i).comp point_cont)).inter
      (isOpen_lt ?_ continuous_const)
    exact continuous_finset_sum _ (fun j _ =>
      ((continuous_apply j).comp point_cont).mul continuous_const)
  have hm : center ∈ S := by
    intro i
    rw [hc]
    refine ⟨by norm_num,?_⟩
    have h : (∑ j, (1/4:ℝ) * A.g i j) ≤ ∑ j : Idx, if j = i then (1:ℝ)/4 else -1/4 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · simp [hj,A.diag]
      rw [if_neg hj]
      linarith [A.off i j (Ne.symm hj)]
    refine h.trans_lt ?_
    fin_cases i <;> simp +decide [Fin.sum_univ_succ] <;> norm_num
  exact Filter.mem_of_superset (ho.mem_nhds hm) fun p hp =>
    ⟨fun i => (hp i).1.le, point_total p, fun i => (hp i).2.le⟩

theorem volume_pos (A : Realization.Gram) (ha : Ordinary A) : 0 < Density.volume A := by
  have hp : 0 ≤ density A := fun _ => div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  apply (integral_pos_iff_support_of_nonneg hp (density_integrable A)).mpr
  rw [Measure.restrict_apply' (region_compact A).measurableSet]
  exact Measure.measure_pos_of_mem_nhds _ <| Filter.mem_of_superset (region_nhds A)
    (fun p h => ⟨(density_pos A ha h).ne',h⟩)

def shape (x : Six) (hx : ∀ i, 0 < x i) : Realization.Gram where
  g i j := if i = j then 1 else -cosh (x (Glue.index i j))
  diag i := by simp
  symm i j := by simp [Glue.index_symm i j,eq_comm]
  off i j h := by rw [if_neg h]; exact neg_lt_neg (Local.cosh_gt (hx _))

theorem ordinary_shape {x : Six} (hx : x ∈ domain) : Ordinary (shape x hx.1) := by
  have h := (Local.angle_iff_disc hx.1 0).mp (hx.2 0)
  unfold Ordinary edge
  simp only [shape, if_neg (by decide : (0 : Idx) ≠ 1), if_neg (by decide : (0 : Idx) ≠ 2),
    if_neg (by decide : (0 : Idx) ≠ 3), if_neg (by decide : (1 : Idx) ≠ 2),
    if_neg (by decide : (1 : Idx) ≠ 3), if_neg (by decide : (2 : Idx) ≠ 3), neg_neg]
  exact h

def blockVolume (x : Six) : ℝ :=
  if hx : ∀ i, 0 < x i then Density.volume (shape x hx) else 0

theorem blockVolume_pos {x : Six} (h : x ∈ domain) : 0 < blockVolume x := by
  rw [blockVolume,dif_pos h.1]
  exact volume_pos _ (ordinary_shape h)

variable {T : Type} (P : Pairing T) [Fintype T]

omit [Fintype T] in
theorem blockVolume_pull (L : Spec.Edge P → ℝ) (hp : ∀ i, 0 < L i)
    (hc : ∀ i, 1 < (cosh ∘ L) i) (t : T) :
    blockVolume (pull P L t) =
      Density.volume (gramOf (Spec.edgeMap P) (cosh ∘ L) hc t) := by
  rw [blockVolume,dif_pos (show ∀ i, 0 < pull P L t i from fun _ => hp _)]
  rfl

theorem energy_integral [Fintype (Spec.Edge P)] (v : ℝ)
    (hd : ∀ x ∈ domain, HasFDerivAt blockVolume (schlafli x) x)
    (hl : Filter.Tendsto (fun t => blockVolume (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v))
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (hc : ∀ i, 1 < (cosh ∘ L) i) :
    energy P (cov (2*v)) L =
      2 * ∑ t, Density.volume (gramOf (Spec.edgeMap P) (cosh ∘ L) hc t) := by
  rw [energy_normalized P v blockVolume hd hl g]
  simp only [blockVolume_pull P L g.1 hc]

end CFMPA.Density
