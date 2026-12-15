import Lean_Code.Foundations.Descent.IdealCircle

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

private theorem tangent_unit {x : H} {n : V4} (hx : x ∈ plane n) :
    ∃ v, lorentz v n = 0 ∧ lorentz v x.val = 0 ∧ lorentz v v = 1 := by
  change lorentz x.val n = 0 at hx
  obtain ⟨w,hn,hp⟩ : ∃ w, lorentz w n = 0 ∧ 0 < lorentz w w := by
    by_cases h : n 1 = 0
    · let w : V4 := fun i => if i = 1 then 1 else 0
      exact ⟨w,by simp +decide [lorentz,w,h],by simp +decide [lorentz,w]⟩
    · let w : V4 := fun i => if i = 1 then n 2 else if i = 2 then -n 1 else 0
      refine ⟨w,?_,?_⟩
      · simp +decide [lorentz,w]; ring
      · simp +decide [lorentz,w]
        nlinarith [sq_pos_of_ne_zero h,sq_nonneg (n 2)]
  let v := w + lorentz w x.val • x.val
  have vn : lorentz v n = 0 := by unfold v; rw [lorentz_add,lorentz_scale,hn,hx]; ring
  have vx : lorentz v x.val = 0 := by unfold v; rw [lorentz_add,lorentz_scale,x.property.1]; ring
  have vv : 0 < lorentz v v := by
    conv_rhs => arg 1; unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap x.val v,vx,lorentz_swap w v]
    unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap x.val w]
    nlinarith [sq_nonneg (lorentz w x.val)]
  refine ⟨(Real.sqrt (lorentz v v))⁻¹ • v,by rw [lorentz_scale,vn,mul_zero],
    by rw [lorentz_scale,vx,mul_zero],?_⟩
  rw [lorentz_scale,lorentz_swap v (_ • _),lorentz_scale,← mul_assoc,← pow_two,
    inv_pow,Real.sq_sqrt vv.le,inv_mul_cancel₀ vv.ne']

variable {J : Type} {p : J → Space} {n : V4} {K : Set H}

theorem circle_span (hn : lorentz n n = 1) (inc : plane n ⊆ K)
    (surj : ideal K ⊆ Set.range p) : CircleSpan p n := by
  intro x hx
  obtain ⟨v,vn,vx,vv⟩ := tangent_unit hx
  change lorentz x.val n = 0 at hx
  let S := Submodule.span ℝ {w : V4 | ∃ i, w = light (p i) ∧ lorentz w n = 0}
  have mem (a : ℝ) (ha : a^2 = 1) : x.val + a • v ∈ S := by
    let w := x.val + a • v
    have wn : lorentz w n = 0 := by unfold w; rw [lorentz_add,lorentz_scale,hx,vn]; ring
    have wx : lorentz w x.val = -1 := by unfold w; rw [lorentz_add,lorentz_scale,x.property.1,vx]; ring
    have wv : lorentz w v = a := by
      unfold w
      rw [lorentz_add,lorentz_scale,lorentz_swap x.val v,vx,vv]
      ring
    have ww : lorentz w w = 0 := by
      conv_lhs => arg 1; unfold w
      rw [lorentz_add,lorentz_scale,lorentz_swap x.val w,lorentz_swap v w,wx,wv]
      nlinarith
    have ne : w ≠ 0 := by
      intro hw
      rw [hw] at wx
      norm_num [lorentz] at wx
    obtain ⟨hu,he⟩ := direction_unit ww ne
    have hw : w 0 ≠ 0 := by
      intro h0
      rw [h0,zero_smul] at he
      exact ne he
    have hz : lorentz (light (direction w)) n = 0 := by
      rw [he,lorentz_scale] at wn
      exact (mul_eq_zero.mp wn).resolve_left hw
    obtain ⟨i,hi⟩ := surj (circle_ideal hn inc hu hz)
    change w ∈ S
    rw [he]
    exact S.smul_mem _ (Submodule.subset_span ⟨i,congrArg light hi.symm,hz⟩)
  have he := S.smul_mem (1/2:ℝ) (S.add_mem (mem 1 (by norm_num)) (mem (-1) (by norm_num)))
  have eq : (1/2:ℝ) • (x.val + (1:ℝ) • v + (x.val + (-1:ℝ) • v)) = x.val := by module
  rw [eq] at he
  exact he

theorem span_of_circles {m : V4} (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (dis : Disjoint (plane n) (plane m)) (sn : CircleSpan p n) (sm : CircleSpan p m) :
    Submodule.span ℝ (Set.range (light ∘ p)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (light ∘ p))
  have mem {a : V4} {x : H} (sp : CircleSpan p a) (hx : x ∈ plane a) : x.val ∈ S := by
    refine Submodule.span_mono ?_ (sp x hx)
    rintro _ ⟨i,rfl,_⟩
    exact ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := plane_point hn
  obtain ⟨y,hy⟩ := plane_point hm
  have inside (v : V4) (hv : lorentz v n = 0) : v ∈ S := by
    let a := lorentz v x.val
    let b := lorentz v v
    let t := 2*|a| + |b| + 1
    have ht : 1 ≤ t := by unfold t; linarith [abs_nonneg a,abs_nonneg b]
    have big : b+2*t*a-t^2 < 0 := by
      have s : 2*a + |b| + 1 ≤ t := by unfold t; linarith [le_abs_self a]
      nlinarith [mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ t),
        mul_le_mul_of_nonneg_right ht (abs_nonneg b),le_abs_self b]
    have neg : lorentz (v+t • x.val) (v+t • x.val) < 0 := by
      rw [lorentz_add,lorentz_scale,lorentz_swap v _,lorentz_swap x.val _,lorentz_add,
        lorentz_scale,lorentz_swap x.val v,lorentz_add,lorentz_scale,x.property.1]
      unfold a b at big
      linarith
    obtain ⟨z,k,hk,hz,_⟩ := timelike_lift neg
    have hz' : z ∈ plane n := by
      change lorentz x.val n = 0 at hx
      change lorentz z.val n = 0
      rw [hz,lorentz_scale,lorentz_add,lorentz_scale,hv,hx]
      ring
    have hh := S.smul_mem k⁻¹ (mem sn hz')
    rw [hz,inv_smul_smul₀ hk] at hh
    simpa using S.sub_mem hh (S.smul_mem t (mem sn hx))
  apply top_unique
  intro v _
  have ny : lorentz y.val n ≠ 0 := fun h => Set.disjoint_left.mp dis h hy
  let t := -lorentz v n / lorentz y.val n
  have h : lorentz (v+t • y.val) n = 0 := by
    unfold t
    rw [lorentz_add,lorentz_scale,div_mul_cancel₀ _ ny]
    ring
  simpa using S.sub_mem (inside _ h) (S.smul_mem t (mem sm hy))

end
end CFMP7.Descent.Rigidity
