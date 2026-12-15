import Lean_Code.Proofs.Local.Across

/-! R2 §12. A compact search segment from a point of the developed
region to the foot on any chosen truncation wall. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Set
variable {I J : Type} {n : I → V4}

theorem ray {x : H} (hx : x ∈ wallRegion n) (hn : WallNormals n) (l : I) :
    ∃ (R : ℝ) (γ : Icc (0:ℝ) R → H), 0 ≤ R ∧ Continuous γ ∧
      (∀ r, γ r ∈ wallRegion n) ∧
      (∀ r, ∃ c : ℝ, 0 < c ∧ (γ r).val = c • (x.val + r.val • n l)) ∧
      (∀ r, r.val = R → lorentz (γ r).val (n l) = 0) := by
  let R := -lorentz x.val (n l)
  have hR : 0 ≤ R := neg_nonneg.mpr (hx _)
  let z (r : Icc (0:ℝ) R) := x.val + r.val • n l
  have hw (r) : lorentz (z r) (n l) = r.val - R := by
    unfold z; rw [lorentz_add,lorentz_scale,hn.1]
    unfold R
    ring
  have ht (r) : lorentz (z r) (z r) < 0 := by
    change lorentz (x.val + r.val • n l) (z r) < 0
    rw [lorentz_add,lorentz_scale,lorentz_swap _ (z r),lorentz_swap (n l) _,hw]
    unfold z
    rw [lorentz_add,lorentz_scale,lorentz_swap (n l) _,x.property.1]
    linarith only [mul_nonpos_of_nonneg_of_nonpos r.property.1 (sub_nonpos.mpr r.property.2),
      mul_nonpos_of_nonneg_of_nonpos r.property.1 (hx l)]
  have hs (r) : 0 < z r 0 := by
    change 0 < x.val 0 + r.val * n l 0
    rcases le_total 0 (n l 0) with h | h
    · exact add_pos_of_pos_of_nonneg x.property.2 (mul_nonneg r.property.1 h)
    have hsq := wall_square x (hn.1 l)
    have hr : -R = lorentz x.val (n l) := neg_neg _
    rw [← hr] at hsq
    apply pos_of_mul_pos_right _ x.property.2.le
    linarith only [hsq,sq_nonneg (n l 0),sq_pos_of_pos x.property.2,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right r.property.2 h) x.property.2.le]
  let c (r) := (Real.sqrt (-lorentz (z r) (z r)))⁻¹
  have hc (r) : 0 < c r := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (ht _)))
  have hu (r) : lorentz (c r • z r) (c r • z r) = -1 := by
    rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two]
    unfold c
    rw [inv_pow,Real.sq_sqrt (neg_nonneg.mpr (ht r).le)]
    field_simp [(ht r).ne]
  let γ (r : Icc (0:ℝ) R) : H := ⟨_,hu r,mul_pos (hc r) (hs r)⟩
  refine ⟨R,γ,hR,?_,?_,fun r => ⟨c r,hc r,rfl⟩,?_⟩
  · have hz : Continuous z := by unfold z; fun_prop
    have hc' : Continuous c := by
      apply Continuous.inv₀
      · unfold lorentz
        fun_prop
      · exact fun r => (Real.sqrt_pos.mpr (neg_pos.mpr (ht r))).ne'
    exact (hc'.smul hz).subtype_mk _
  · intro r j
    change lorentz (c r • z r) (n j) ≤ 0
    rw [lorentz_scale]
    apply mul_nonpos_of_nonneg_of_nonpos (hc r).le
    by_cases h : l = j
    · rw [← h,hw]; exact sub_nonpos.mpr r.property.2
    unfold z
    rw [lorentz_add,lorentz_scale]
    exact add_nonpos (hx j) (mul_nonpos_of_nonneg_of_nonpos r.property.1
      ((hn.2 _ _ h).1.trans (by norm_num)))
  · intro r hr
    change lorentz (c r • z r) (n l) = 0
    rw [lorentz_scale,hw,hr,sub_self,mul_zero]

theorem first_exit {R : ℝ} {a b : Vec} {r : Icc (0:ℝ) R}
    (hr : ∀ i, 0 ≤ a i + r.val * b i)
    (he : ¬ ∀ i, 0 ≤ a i + R * b i) :
    ∃ (s : Icc (0:ℝ) R) (i : Idx), (∀ j, 0 ≤ a j + s.val * b j) ∧
      a i + s.val * b i = 0 ∧ b i < 0 := by
  classical
  let S := Finset.univ.filter fun i => b i < 0
  have ne : S.Nonempty := by
    push Not at he
    obtain ⟨i,hi⟩ := he
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    by_contra! h
    linarith [hr i,mul_le_mul_of_nonneg_right r.property.2 h]
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (fun j => a j / (-b j)) ne
  have hbi := (Finset.mem_filter.mp hi).2
  let s := a i / (-b i)
  have hs : r.val ≤ s := (le_div_iff₀ (neg_pos.mpr hbi)).mpr (by linarith [hr i])
  have hm (j : Idx) : 0 ≤ a j + s * b j := by
    rcases lt_or_ge (b j) 0 with h|h
    · have h' : s ≤ a j / (-b j) := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      linarith [(le_div_iff₀ (neg_pos.mpr h)).mp h']
    · linarith [hr j,mul_le_mul_of_nonneg_right hs h]
  have hs' : s ≤ R := by
    by_contra! h
    apply he
    intro j
    rcases lt_or_ge (b j) 0 with hj | hj
    · linarith [hm j,mul_le_mul_of_nonpos_right h.le hj.le]
    · linarith [hr j,mul_le_mul_of_nonneg_right r.property.2 hj]
  refine ⟨⟨s,r.property.1.trans hs,hs'⟩,i,hm,?_,hbi⟩
  change a i + s * b i = 0
  have hh : s * (-b i) = a i := div_mul_cancel₀ _ (neg_pos.mpr hbi).ne'
  linarith

end CFMPA.Kojima
