import Lean_Code.Foundations.Winding.PunctureLift

/-! R2. Small relative neighborhoods in the closed cube have real
arguments after deletion of their center, including boundary centers. -/
namespace CFMP7.Winding.Puncture
open Real Ball Set Filter Metric
open scoped unitInterval Topology Classical
noncomputable section

def cube := closedBall (0 : V3) 1

variable {F : V3 → ℂ} {p q : V3} {r : ℝ}

theorem convex_local (p : V3) (r : ℝ) :
    ∀ x ∈ cube ∩ ball p r, ∀ y ∈ cube ∩ ball p r, ∀ t, seg x y t ∈ cube ∩ ball p r := by
  intro x hx y hy t
  exact ((convex_closedBall (0:V3) 1).inter (convex_ball p r)) hx hy
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem apex_dist (p : V3) (i : Fin 3) (a : ℝ) : dist (apex p i a) p = |a| := by
  rw [dist_eq_norm,apex,add_sub_cancel_left,Pi.norm_single,Real.norm_eq_abs]

theorem lift_cube (hp : p ∈ cube) (hr : 0 < r)
    (hc : ContinuousOn F ((cube ∩ ball p r) \ {p}))
    (hn : ∀ x ∈ (cube ∩ ball p r) \ {p}, F x ≠ 0) :
    LiftOn F ((cube ∩ ball p r) \ {p}) := by
  have hp' : ‖p‖ ≤ 1 := by simpa [cube] using hp
  rcases hp'.lt_or_eq with h|h
  · obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr (sub_pos.mpr h))
    obtain ⟨ha',ha''⟩ := lt_min_iff.mp ha'
    have hm (i : Fin 3) (s : ℝ) (hs : |s| = a) : apex p i s ∈ cube ∩ ball p r := by
      have hd := (apex_dist p i s).trans hs
      refine ⟨?_,hd.trans_lt ha'⟩
      change dist _ _ ≤ _
      have ht := dist_triangle (apex p i s) p 0
      rw [hd,dist_zero_right p] at ht
      linarith
    have e := abs_of_pos ha
    exact lift_inside (convex_local _ _) ha (hm 0 a e) (hm 1 a e) (hm 2 a e)
      (hm 2 (-a) ((abs_neg _).trans e)) hc hn
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr zero_lt_one)
  obtain ⟨ha',ha''⟩ := lt_min_iff.mp ha'
  let z := (1-a) • p
  have hz : ‖z‖ < 1 := by
    rw [show z = _ from rfl,norm_smul,h,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ha'')]
    linarith
  have hz' : z ∈ cube ∩ ball p r := by
    refine ⟨by simpa [cube] using hz.le,?_⟩
    rw [mem_ball,dist_eq_norm,show z - p = -a • p by unfold z; rw [sub_smul,one_smul,neg_smul]; abel,
      norm_smul,h,Real.norm_eq_abs,abs_neg,abs_of_pos ha,mul_one]
    exact ha'
  apply lift_star hc hn (p := z)
  intro x hx t
  refine ⟨convex_local _ _ _ hz' _ hx.1 t,?_⟩
  rcases t.property.2.lt_or_eq with ht|ht
  · intro he
    change seg z x t = p at he
    have hx' : ‖x‖ ≤ 1 := by simpa [cube] using hx.1.1
    have hlt : ‖seg z x t‖ < 1 := by
      unfold seg
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [norm_smul,norm_smul (t:ℝ) x,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht),
        abs_of_nonneg t.property.1]
      linarith only [mul_lt_mul_of_pos_left hz (sub_pos.mpr ht),
        mul_le_mul_of_nonneg_left hx' t.property.1]
    rw [he,h] at hlt
    exact lt_irrefl _ hlt
  rw [show t = 1 from Subtype.ext ht,seg_one]
  exact hx.2

end
end CFMP7.Winding.Puncture
