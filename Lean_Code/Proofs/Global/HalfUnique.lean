import Lean_Code.Proofs.Global.TransportWall

/-! R2 §3. Uniqueness of the unit outward normal of a germ of a
closed hyperbolic half-space. -/
noncomputable section
namespace CFMPA.Development
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set

theorem small_push (x : H) (z : V4) {P : H → Prop} (hp : ∀ᶠ u in 𝓝 x, P u) :
    ∃ (y : H) (r t : ℝ), P y ∧ 0 < r ∧ 0 < t ∧ y.val = r • (x.val + t • z) := by
  let K := {u | P u}
  have hx : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hp
  obtain ⟨U,hu,h⟩ := isOpen_induced_iff.mp (isOpen_interior (s := K))
  have hU : x.val ∈ U := by change x ∈ Subtype.val ⁻¹' U; rwa [h]
  let v (t : ℝ) := x.val + t • z
  have hv : Continuous v := by unfold v; fun_prop
  have hq : Continuous (fun t => -lorentz (v t) (v t)) := by unfold lorentz; fun_prop
  have h0 : v 0 = x.val := by simp [v]
  let r (t) := (Real.sqrt (-lorentz (v t) (v t)))⁻¹
  have hq0 : -lorentz (v 0) (v 0) = 1 := by rw [h0,x.property.1,neg_neg]
  have hr : ContinuousAt r 0 := hq.sqrt.continuousAt.inv₀ (by simp [hq0])
  have he : r 0 • v 0 = x.val := by simp [r,h0,x.property.1]
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), r t • v t ∈ U :=
    (hr.smul hv.continuousAt).eventually (hu.mem_nhds (by change r 0 • v 0 ∈ U; rw [he]; exact hU))
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), 0 < v t 0 :=
    ((continuous_apply _).comp hv).continuousAt.eventually (eventually_gt_nhds
      (by rw [Function.comp_apply,h0]; exact x.property.2))
  have hp := (hq.tendsto 0).eventually (eventually_gt_nhds (by rw [hq0]; exact zero_lt_one))
  obtain ⟨t,tpos,ht',ht0,hpos⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and ((hh.and (ht.and hp)).filter_mono nhdsWithin_le_nhds)).exists
  have hrt : 0 < r t := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hunit : lorentz (r t • v t) (r t • v t) = -1 := by
    rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two]
    unfold r
    rw [inv_pow,Real.sq_sqrt hpos.le]
    field_simp [(neg_pos.mp hpos).ne]
  let y : H := ⟨_,hunit,mul_pos hrt ht0⟩
  have hy : y ∈ interior K := by rw [← h]; exact ht'
  exact ⟨y,r t,t,interior_subset hy,hrt,tpos,rfl⟩

theorem half_unique {n m : V4} (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (z : H) (hz : z ∈ plane n) (hw : z ∈ plane m)
    (he : ∀ᶠ u in 𝓝 z, lorentz u.val n ≤ 0 ↔ lorentz u.val m ≤ 0) : n = m := by
  change lorentz z.val n = 0 at hz
  change lorentz z.val m = 0 at hw
  have em (u v w : V4) : lorentz (u-v) w = lorentz u w - lorentz v w := by
    simp [lorentz];ring
  have mul_nonpos_iff_of_pos_left {r x : ℝ} (hr : 0 < r) : r*x ≤ 0 ↔ x ≤ 0 := by
    simpa using (mul_le_mul_iff_right₀ hr (b := x) (c := 0))
  obtain ⟨y,r,t,hy,hr,ht,eq⟩ := small_push z (n-m) he
  rw [eq,lorentz_scale,lorentz_scale,lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,hz,hw,
    zero_add,zero_add,mul_nonpos_iff_of_pos_left hr,mul_nonpos_iff_of_pos_left hr,
    mul_nonpos_iff_of_pos_left ht,mul_nonpos_iff_of_pos_left ht,em,em,hn,hm,lorentz_swap m n] at hy
  have hh : lorentz n m = 1 := by
    rcases le_total (lorentz n m) 1 with h|h
    · linarith [hy.mpr (sub_nonpos.mpr h)]
    linarith [hy.mp (sub_nonpos.mpr h)]
  have he' : lorentz (n-m) z.val = 0 := by
    rw [em,lorentz_swap n _,lorentz_swap m _,hz,hw,sub_zero]
  apply sub_eq_zero.mp
  apply (tangent_positive z _ he').2
  rw [em,lorentz_swap n _,lorentz_swap m _,em,em,hn,hm,hh,lorentz_swap m n,hh]
  norm_num

end CFMPA.Development
