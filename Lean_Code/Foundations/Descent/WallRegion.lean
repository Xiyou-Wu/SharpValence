import Lean_Code.Foundations.Descent.BoundaryMap

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Filter Topology
noncomputable section

variable {I : Type} {n : I → V4}

def wallRegion (n : I → V4) := {x : H | ∀ i, lorentz x.val (n i) ≤ 0}

theorem continuous_wall (v : V4) : Continuous (fun x : H => lorentz x.val v) := by
  have h : Continuous (fun y : V4 => lorentz y v) := by unfold lorentz;fun_prop
  exact h.comp continuous_subtype_val

theorem wall_closed (n : I → V4) : IsClosed (wallRegion n) := by
  have h : wallRegion n = ⋂ i, {x : H | lorentz x.val (n i) ≤ 0} := by
    ext x; simp [wallRegion]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_le (continuous_wall _) continuous_const

theorem wall_square (x : H) {v : V4} (h : lorentz v v = 1) :
    0 ≤ (x.val 0)^2 - (v 0)^2 - 2 * v 0 * x.val 0 * lorentz x.val v := by
  have hu := x.property.1
  have he : (x.val 0)^2 - (v 0)^2 - 2 * v 0 * x.val 0 * lorentz x.val v =
      (v 0 * x.val 1 - x.val 0 * v 1)^2 + (v 0 * x.val 2 - x.val 0 * v 2)^2 +
      (v 0 * x.val 3 - x.val 0 * v 3)^2 := by
    unfold lorentz at *
    linear_combination -(v 0)^2 * hu - (x.val 0)^2 * h
  rw [he];positivity

private theorem finite_near (hn : ∀ i, lorentz (n i) (n i) = 1)
    (sep : ∀ i j, i ≠ j → lorentz (n i) (n j) ≤ -1) (R : ℝ) :
    ∃ S : Finset I, ∀ i, |n i 0| ≤ R → i ∈ S := by
  have h := separated_summable (fun i => pole (n i)) (fun i => 1/size (n i))
    (fun i => pole_unit (hn i)) (fun i => one_div_pos.mpr (size_pos _))
    (fun i => one_div_le_one_div_of_le one_pos (size_one (n i)) |>.trans (by norm_num))
    (fun i j he => pole_sep (hn i) (hn j) (sep i j he))
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp h (1/(1+R^2)) (by positivity)
  refine ⟨S,fun i hi => ?_⟩
  by_contra he
  have hh := hS {i} (Finset.disjoint_singleton_left.mpr he)
  rw [Finset.sum_singleton,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow,one_pow,size_sq] at hh
  exact hh.not_ge (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_abs (n i 0), pow_le_pow_left₀ (abs_nonneg (n i 0)) hi 2]))

theorem wall_interior (hn : ∀ i, lorentz (n i) (n i) = 1)
    (sep : ∀ i j, i ≠ j → lorentz (n i) (n j) ≤ -1) {x : H}
    (hx : ∀ i, lorentz x.val (n i) < 0) : x ∈ interior (wallRegion n) := by
  obtain ⟨S,hS⟩ := finite_near hn sep (x.val 0+1)
  have hc : Continuous (fun y : H => y.val 0) := (continuous_apply _).comp continuous_subtype_val
  have e : ∀ᶠ y in 𝓝 x, ∀ i : S, lorentz y.val (n i) < 0 :=
    eventually_all.mpr fun i => ((continuous_wall _).tendsto x).eventually (eventually_lt_nhds (hx i))
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [e,(hc.tendsto x).eventually (eventually_lt_nhds
    (by linarith : x.val 0 < x.val 0+1))] with y hy hy'
  intro i
  by_contra! h
  have py := y.property.2
  have px := x.property.2
  have lo : -(x.val 0 + 1) ≤ n i 0 := by
    by_contra! hh
    have hh' : n i 0 < 0 := by linarith
    nlinarith [wall_square x (hn i),
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hh' px) (hx i)]
  have up : n i 0 ≤ x.val 0+1 := by
    by_contra! hh
    have hh' : 0 < n i 0 := by linarith
    nlinarith [wall_square y (hn i),mul_pos (mul_pos hh' py) h]
  exact h.not_ge (hy ⟨i,hS i (abs_le.mpr ⟨lo,up⟩)⟩).le

end
end CFMP7.Descent.Rigidity
