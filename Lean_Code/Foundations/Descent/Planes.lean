import Lean_Code.Foundations.Descent.Feet

/-! R1 §7. Finite Hausdorff distance forces the exact correspondence of
specified complete planes. No ideal-boundary limit argument is required. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

private theorem perp (n : V4) : ∃ w, lorentz w n = 0 ∧ 0 < lorentz w w := by
  by_cases h : n 1 = 0
  · let w : V4 := fun i => if i = 1 then 1 else 0
    exact ⟨w, by simp +decide [w, lorentz, h], by simp +decide [w,lorentz]⟩
  · let w : V4 := fun i => if i = 1 then n 2 else if i = 2 then -n 1 else 0
    refine ⟨w, ?_, ?_⟩
    · simp +decide [lorentz, w]
      ring
    · simp +decide [lorentz, w]
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (n 2)]

private theorem tangent (n : V4) (x : H) (hx : x ∈ plane n) :
    ∃ v, lorentz v n = 0 ∧ lorentz v x.val = 0 ∧ lorentz v v = 1 := by
  obtain ⟨w,hw,hpos⟩ := perp n
  let u := w + lorentz w x.val • x.val
  have ux : lorentz u x.val = 0 := by
    simp only [u,lorentz_add,lorentz_scale,x.property.1]
    ring
  have un : lorentz u n = 0 := by
    change lorentz x.val n = 0 at hx
    simp only [u,lorentz_add,lorentz_scale,hx,hw]
    ring
  have pu : 0 < lorentz u u := by
    conv_rhs => arg 1; unfold u
    rw [lorentz_add, lorentz_scale, lorentz_swap x.val u, ux, lorentz_swap w u]
    simp only [u,lorentz_add,lorentz_scale,lorentz_swap x.val w]
    nlinarith [sq_nonneg (lorentz w x.val)]
  refine ⟨(Real.sqrt (lorentz u u))⁻¹ • u, by rw [lorentz_scale, un, mul_zero],
    by rw [lorentz_scale, ux, mul_zero], ?_⟩
  rw [lorentz_scale, lorentz_swap u (_ • _), lorentz_scale, ← mul_assoc, ← pow_two,
    inv_pow, Real.sq_sqrt pu.le, inv_mul_cancel₀ pu.ne']

private theorem vanish {n : V4} {F : V4 → ℝ} (hadd : ∀ a b, F (a+b) = F a + F b)
    (hsc : ∀ (t : ℝ) a, F (t • a) = t * F a) {C : ℝ}
    (bounded : ∀ x ∈ plane n, |F x.val| ≤ C) (x : H) (hx : x ∈ plane n) :
    F x.val = 0 := by
  obtain ⟨v,hv,hvx,hvv⟩ := tangent n x hx
  have hb (z : V4) (hz : lorentz z z = -1) (hn : lorentz z n = 0) : |F z| ≤ C := by
    rcases lt_trichotomy 0 (z 0) with hp|hp|hp
    · exact bounded ⟨z,hz,hp⟩ hn
    · unfold lorentz at hz
      rw [← hp] at hz
      nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    · have h1 : lorentz ((-1 : ℝ) • z) ((-1 : ℝ) • z) = -1 := by
        rw [lorentz_scale, lorentz_swap z (_ • _), lorentz_scale, hz]
        norm_num
      have h2 : ((-1 : ℝ) • z) 0 > 0 := by simpa using hp
      have h3 : lorentz ((-1 : ℝ) • z) n = 0 := by rw [lorentz_scale, hn, mul_zero]
      have h4 : |F ((-1 : ℝ) • z)| ≤ C := bounded ⟨_,h1,h2⟩ h3
      rw [hsc, neg_one_mul, abs_neg] at h4
      exact h4
  by_contra ne
  have hC := (abs_nonneg _).trans (bounded x hx)
  let t := (C+1) / |F x.val|
  let a := Real.sqrt (1 + t^2)
  have he : a^2 = 1 + t^2 := Real.sq_sqrt (by positivity)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have lt : t < a := by nlinarith
  have big : C < |a * F x.val| := by
    rw [abs_mul, abs_of_nonneg ha]
    have h := (div_lt_iff₀ (abs_pos.mpr ne)).mp lt
    linarith
  have ray (s : ℝ) (hs : s^2 = t^2) : |a * F x.val + s * F v| ≤ C := by
    change lorentz x.val n = 0 at hx
    rw [← hsc, ← hsc, ← hadd]
    apply hb
    · have hz1 : lorentz x.val (a • x.val + s • v) = -a := by
        rw [lorentz_swap, lorentz_add, lorentz_scale, lorentz_scale, hvx,x.property.1]
        ring
      have hz2 : lorentz v (a • x.val + s • v) = s := by
        rw [lorentz_swap, lorentz_add, lorentz_scale, lorentz_scale, hvv, lorentz_swap x.val v, hvx]
        ring
      rw [lorentz_add, lorentz_scale, lorentz_scale, hz1, hz2]
      nlinarith
    · rw [lorentz_add, lorentz_scale, lorentz_scale, hx, hv]
      ring
  obtain ⟨l1,r1⟩ := abs_le.mp (ray t rfl)
  obtain ⟨l2,r2⟩ := abs_le.mp (ray (-t) (neg_sq _))
  exact big.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

variable {d : H → H → ℝ}

private theorem from_bound (hd : Distance d) {x y : H} {n : V4} {B : ℝ}
    (hn : lorentz n n = 1) (hy : y ∈ plane n) (h : d x y ≤ B) :
    |lorentz x.val n| ≤ Real.cosh B := by
  have hp := (projection y n x.val hn hy).1
  rw [x.property.1] at hp
  have h1 : Real.cosh (d x y) ≤ Real.cosh B :=
    le_of_not_gt fun hlt => h.not_gt ((cosh_lt ((hd x y).1.trans h) (hd x y).1).mp hlt)
  have h2 : 0 < Real.cosh (d x y) := by rw [Real.cosh_eq]; positivity
  rw [(hd x y).2] at h1 h2
  exact le_trans (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) h1

private theorem symm_d (hd : Distance d) (x y : H) : d x y = d y x := by
  have e : Real.cosh (d x y) = Real.cosh (d y x) := by
    rw [(hd x y).2, (hd y x).2, lorentz_swap]
  exact le_antisymm (le_of_not_gt fun h =>
    e.not_gt ((cosh_lt (hd y x).1 (hd x y).1).mpr h))
    (le_of_not_gt fun h => e.not_lt ((cosh_lt (hd x y).1 (hd y x).1).mpr h))

private theorem plane_subset (hd : Distance d) (G : H ≃ H)
    (isoG : ∀ x y, d (G x) (G y) = d x y) {n m : V4} {B : ℝ}
    (hm : lorentz m m = 1)
    (bound : ∀ u ∈ G '' plane n, ∃ v ∈ plane m, d u v ≤ B) :
    G '' plane n ⊆ plane m := by
  obtain ⟨A,_,ha⟩ := linear_extension hd G isoG
  have he : ∀ x ∈ plane n, |lorentz (A x.val) m| ≤ Real.cosh B := by
    intro x hx
    obtain ⟨v,hv,h⟩ := bound (G x) ⟨x,hx,rfl⟩
    rw [← ha]
    exact from_bound hd hm hv h
  rintro _ ⟨x,hx,rfl⟩
  change lorentz (G x).val m = 0
  rw [ha]
  exact vanish (F := fun u => lorentz (A u) m)
    (fun _ _ => by simp only [map_add,lorentz_add]) (fun _ _ => by simp only [map_smul,lorentz_scale])
    he x hx

theorem plane_matching (hd : Distance d) (G : H ≃ H)
    (isoG : ∀ x y, d (G x) (G y) = d x y) {n m : V4} {B : ℝ}
    (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (forward : ∀ u ∈ G '' plane n, ∃ v ∈ plane m, d u v ≤ B)
    (backward : ∀ v ∈ plane m, ∃ u ∈ G '' plane n, d u v ≤ B) :
    G '' plane n = plane m := by
  refine Set.Subset.antisymm (plane_subset hd G isoG hm forward) ?_
  have hi (x y) : d (G.symm x) (G.symm y) = d x y := by
    rw [← isoG, G.apply_symm_apply, G.apply_symm_apply]
  have rev : G.symm '' plane m ⊆ plane n := by
    apply plane_subset hd G.symm hi (B := B) hn
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨x,hx,rfl⟩, h⟩ := backward _ hv
    refine ⟨x,hx,?_⟩
    rw [← isoG, G.apply_symm_apply, symm_d hd]
    exact h
  intro v hv
  exact ⟨G.symm v, rev ⟨v,hv,rfl⟩, G.apply_symm_apply v⟩

end
end CFMP7.Descent.Rigidity

