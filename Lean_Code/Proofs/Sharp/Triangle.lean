import Lean_Code.Proofs.Global.Line
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Midpoint subdivision for a continuous one-form satisfying the
parallelogram identity in the positive orthant. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.Global CFMP7.Cell Set Filter Topology

private theorem scale_eval (x v : Six) (r : ℝ) :
    evalAngle x (r • v) = r * evalAngle x v := by
  simp [evalAngle, Finset.mul_sum, mul_assoc]

private theorem double_work (x v : Six) :
    work x (v + v) = work x v + work (x + v) v := by
  let f := fun t : ℝ => evalAngle (x + t • v) v
  have hc : Continuous f := (eval_cont v).comp (by fun_prop)
  have he : work x (v + v) = ∫ t in (0:ℝ)..2, f t := by
    rw [← two_smul ℝ v, work]
    simp only [scale_eval, smul_smul, intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul, zero_mul, one_mul, f] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) f 2)
  have he' : work (x+v) v = ∫ t in (1:ℝ)..2, f t := by
    simpa only [add_zero, show (1:ℝ)+1=2 by norm_num, f, add_smul, one_smul,
      ← add_assoc, work] using
      (intervalIntegral.integral_comp_add_left (a := 0) (b := 1) f 1)
  rw [he, he']
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm

private def Pos (x : Six) : Prop := ∀ i, 0 < x i

private theorem pos_segment {x v : Six} (hx : Pos x) (hv : Pos (x + v))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Pos (x + t • v) := by
  intro i
  have h := hv i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  nlinarith [mul_pos (sub_pos.mpr ht.2) (hx i), mul_pos ht.1 h]

private theorem rectangle (hr : RectangleRule) (x v w : Six)
    (hx : Pos x) (hv : Pos (x+v)) (hw : Pos (x+w)) (he : Pos (x+v+w)) :
    work x v + work (x+v) w = work x w + work (x+w) v := by
  apply hr
  intro s hs t ht
  apply pos_segment (pos_segment hx hv hs) _ ht
  rw [add_right_comm]
  apply pos_segment hw _ hs
  rwa [add_right_comm]

private theorem double_defect (hr : RectangleRule) (x v w : Six)
    (hx : Pos x) (hy : Pos (x + (v+v))) (hz : Pos (x + ((v+w)+(v+w)))) :
    work x (v+v) + work (x + (v+v)) (w+w) - work x ((v+w)+(v+w)) =
    2 * (work x v + work (x+v) w - work x (v+w)) := by
  have mid (a b : Six) (h : Pos a) (k : Pos (a + (b+b))) : Pos (a+b) := by
    intro i
    have H := k i
    simp only [Pi.add_apply] at H ⊢
    linarith [h i]
  have hb := mid x v hx hy
  have hd := mid x (v+w) hx hz
  have he := mid (x+(v+v)) w hy (by convert hz using 1; abel)
  have h1 := rectangle hr (x+v) v w hb
    (by rwa [add_assoc]) (by rwa [add_assoc]) (by rwa [add_assoc x v v])
  have h2 := rectangle hr x v (v+w) hx hb hd (by convert he using 1; abel)
  have h3 := rectangle hr (x+v) w (v+w) hb (by rwa [add_assoc])
    (by convert he using 1; abel) (by convert hz using 1; abel)
  rw [double_work, double_work _ w, double_work _ (v+w)]
  rw [add_assoc x v v, add_assoc x v w] at h1
  rw [add_assoc x v w, show x+v+(v+w) = x+(v+v)+w by abel] at h3
  linarith only [h1,h2,h3]

private def side (x a v : Six) (r : ℝ) :=
  ∫ t : ℝ in (0:ℝ)..1, evalAngle (x + r • a + t • (r • v)) v

private theorem side_cont (x a v : Six) : Continuous (side x a v) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (eval_cont v).comp (by fun_prop)

private theorem side_mul (x a v : Six) (r : ℝ) :
    r * side x a v r = work (x+r • a) (r • v) := by
  simp only [side, work, scale_eval, intervalIntegral.integral_const_mul]

private theorem side_zero (x a v : Six) : side x a v 0 = evalAngle x v := by
  simp [side]

private def scaled (x v w : Six) (r : ℝ) :=
  side x 0 v r + side x v w r - side x 0 (v+w) r

private theorem scaled_mul (x v w : Six) (r : ℝ) :
    r * scaled x v w r =
    work x (r • v) + work (x + r • v) (r • w) - work x (r • (v+w)) := by
  rw [scaled,mul_sub,mul_add,side_mul,side_mul,side_mul,smul_zero,add_zero]

private theorem defect_zero (hr : RectangleRule) (x v w : Six)
    (hx : Pos x) (hy : Pos (x+v)) (hz : Pos (x+(v+w))) :
    work x v + work (x+v) w = work x (v+w) := by
  have hc : Continuous (scaled x v w) :=
    ((side_cont x 0 v).add (side_cont x v w)).sub (side_cont x 0 (v+w))
  have h0 : scaled x v w 0 = 0 := by
    simp [scaled, side_zero, evalAngle, add_mul, Finset.sum_add_distrib]
  have half (r : ℝ) (hrp : 0 < r) (hr1 : r ≤ 1) :
      scaled x v w (r/2) = scaled x v w r := by
    have pos (u : Six) (hu : Pos (x + u)) : Pos (x + r • u) := by
      rcases hr1.eq_or_lt with rfl | h
      · simpa using hu
      exact pos_segment hx hu ⟨hrp,h⟩
    have hd (u : Six) : (r/2) • u + (r/2) • u = r • u := by
      rw [← add_smul, add_halves]
    have h := double_defect hr x ((r/2) • v) ((r/2) • w) hx
      (by rw [hd]; exact pos _ hy) (by rw [← smul_add, hd]; exact pos _ hz)
    rw [hd, hd w, ← smul_add, hd, ← scaled_mul, ← scaled_mul] at h
    apply mul_left_cancel₀ hrp.ne'
    linarith
  have const (n : ℕ) : scaled x v w ((1/2:ℝ)^n) = scaled x v w 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_one_div, half _ (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)), ih]
  have lim := (hc.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  have he : scaled x v w 1 = 0 :=
    (tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
      (.of_forall const)).symm.trans h0
  have hh := scaled_mul x v w 1
  simp only [he, one_mul, one_smul] at hh
  exact sub_eq_zero.mp hh.symm

theorem triangle (hr : RectangleRule) (x y z : Six)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) :
    work x (y-x) + work y (z-y) = work x (z-x) := by
  have h := defect_zero hr x (y-x) (z-y) hx
    (by simpa [Pos] using hy) (by rw [show x + (y-x+(z-y)) = z by abel]; exact hz)
  rwa [show x + (y-x) = y by abel, show y-x+(z-y) = z-x by abel] at h

end CFMPA.Sharp
