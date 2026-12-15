import Lean_Code.Foundations.Descent.Tile

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization CFMP7.Kernel Filter Topology
noncomputable section

variable {I J : Type} {n : I → V4}

theorem WallNormals.time_finite (hn : WallNormals n) (R : ℝ) :
    ∃ S : Finset I, ∀ i, |n i 0| ≤ R → i ∈ S := by
  have h := separated_summable (fun i => pole (n i)) (fun i => 1/size (n i))
    (fun i => pole_unit (hn.1 i)) (fun i => one_div_pos.mpr (size_pos _))
    (fun i => one_div_le_one_div_of_le one_pos (size_one (n i)) |>.trans (by norm_num))
    (fun i j he => pole_sep (hn.1 i) (hn.1 j) (hn.2 i j he).1)
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp h (1/(1+R^2)) (by positivity)
  refine ⟨S,fun i hi => ?_⟩
  by_contra he
  have hh := hS {i} (Finset.disjoint_singleton_left.mpr he)
  rw [Finset.sum_singleton,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow,one_pow,size_sq] at hh
  exact hh.not_ge (one_div_le_one_div_of_le (by positivity)
    (by nlinarith [sq_abs (n i 0), pow_le_pow_left₀ (abs_nonneg (n i 0)) hi 2]))

theorem wall_time_bound (x : H) {v : V4} (h : lorentz v v = 1) {D : ℝ}
    (hs : lorentz v x.val ∈ Set.Icc (-D) 0) : |v 0| ≤ x.val 0 * (2*D+1) := by
  have hp := x.property.2
  have hd : 0 ≤ D := by linarith [hs.1,hs.2]
  have hw := wall_square x h
  rw [lorentz_swap] at hw
  rw [abs_le]
  constructor
  · by_contra! h'
    have h'': v 0 < -x.val 0 := by nlinarith
    nlinarith only [hw,hp,h'',mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : v 0 ≤ 0) hp.le) hs.2]
  · by_contra! h'
    have h'' : x.val 0 < v 0 := by nlinarith
    have vp := hp.trans h''
    nlinarith only [hw,mul_lt_mul_of_pos_right h' vp,
      mul_lt_mul_of_pos_left h'' hp,mul_le_mul_of_nonneg_left hs.1 (mul_pos vp hp).le]

/-- Every tile near a point has four labels in one finite set.
This deduces local finiteness from the bounded lifts and the wall
packing, with no uniform separation of non-neighboring tiles. -/
theorem tile_locallyFinite (hn : WallNormals n) (t : J → Tile n)
    (inj : Function.Injective (fun j => (t j).label))
    {c : ℝ} (hc : 0 < c) (hb : ∀ j, BoundedShape (t j).A c) :
    LocallyFinite (fun j => Set.range ((t j).point hn)) := by
  classical
  intro x
  let s := {y : H | y.val 0 < x.val 0+1}
  have co : Continuous (fun y : H => y.val 0) := (continuous_apply _).comp continuous_subtype_val
  have hs : s ∈ 𝓝 x := (co.tendsto x).eventually (eventually_lt_nhds (by linarith))
  refine ⟨s,hs,?_⟩
  let D := wallBound c
  obtain ⟨S,hS⟩ := hn.time_finite ((x.val 0+1)*(2*D+1))
  let C := {j : J | (Set.range ((t j).point hn) ∩ s).Nonempty}
  have mem (j : C) (i : Idx) : (t j.val).label i ∈ S := by
    obtain ⟨y,⟨z,rfl⟩,hy⟩ := j.property
    apply hS
    have hD : 0 ≤ D := by unfold D wallBound;positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hy) (by positivity : 0 ≤ 2*D+1))
    apply wall_time_bound _ (hn.1 _)
    rw [Tile.point,Tile.cut]
    exact normalized_row hc (hb _) z.property i
  let f : C → Idx → S := fun j i => ⟨_,mem j i⟩
  have fi : Function.Injective f := by
    intro a b he
    exact Subtype.ext (inj (funext fun i => congrArg Subtype.val (congrFun he i)))
  exact Set.finite_coe_iff.mp (Finite.of_injective f fi)

end
end CFMP7.Descent.Rigidity
