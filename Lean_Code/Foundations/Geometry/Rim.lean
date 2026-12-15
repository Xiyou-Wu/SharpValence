import Lean_Code.Foundations.Geometry.Rays

/-! R1 §5. Algebraic bound for an edge opposite a boundary edge.
    The estimate follows directly from f=1 and a ≤ 32. -/
noncomputable section
namespace CFMP7.Gram
open Real

theorem rim_angle {a b c d e : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hu : a ≤ 32) (hΔ : 0 ≤ delta a b c d e 1) :
    angle a b c d e 1 ≤ π - 1/200 := by
  have hn : -(9/10) * √(face a b d * face a c e) ≤ num a b c d e 1 := by
    have hh : 2 ≤ b*e + c*d := by
      linarith only [one_le_mul_of_one_le_of_one_le hb he,
        one_le_mul_of_one_le_of_one_le hc hd]
    unfold num
    nlinarith only [root_lower ha hb hc hd he,
      one_le_mul_of_one_le_of_one_le hb hc, one_le_mul_of_one_le_of_one_le hd he,
      mul_le_mul_of_nonneg_left hh (zero_le_one.trans ha),
      mul_nonneg (show 0 ≤ 32-a by linarith only [hu]) (show 0 ≤ a+1 by linarith only [ha]),
      ha]
  have hcos : -(9/10) ≤ cos (angle a b c d e 1) := by
    rw [cos_angle ha hb hc hd he hΔ, le_div_iff₀
      (Real.sqrt_pos.mpr (mul_pos (face_pos ha hb hd) (face_pos ha hc he)))]
    exact hn
  have hs : (9:ℝ)/10 < Real.cos (1/200) := by
    have h := neg_le_of_abs_le (Real.cos_bound (x := 1/200) (by norm_num))
    norm_num at h
    linarith only [h]
  by_contra! h
  have h' := Real.cos_lt_cos_of_nonneg_of_le_pi
    (by linarith only [Real.pi_gt_three] : 0 ≤ π - 1/200) (Real.arccos_le_pi _) h
  rw [Real.cos_pi_sub] at h'
  unfold angle at hcos
  linarith only [h',hcos,hs]

end CFMP7.Gram
namespace CFMP7.Ball

variable {V : Type} {D : Complex V} {t : Tet V} {p : V → V3}

theorem axes_comp (t : Tet V) (a : Pair) : axes t a = t ∘ axes id a := by
  obtain ⟨i,b⟩ := a
  funext k
  fin_cases i <;> cases b <;> fin_cases k <;> rfl

theorem axes_inj (ht : Function.Injective t) (a : Pair) : Function.Injective (axes t a) := by
  have h : ∀ a : Pair, ∀ i j, axes id a i = axes id a j → i = j := by decide
  rw [axes_comp]
  exact ht.comp (fun i j => h a i j)

theorem axes_mem (t : Tet V) (a : Pair) (j : Fin 4) : axes t a j ∈ Set.range t :=
  ⟨axes id a j, by rw [axes_comp t a]; rfl⟩

theorem axis_lower (h : Representative D p) {x y : V} (hi : inner D x y) :
    1 < X p x y := by
  have he := h.2.1 x y hi.1
  rw [if_neg hi.2.2] at he
  exact he

theorem axes_inner (i : Fin 3)
    (h : inner D (axes t (i,true) 0) (axes t (i,true) 1))
    (h' : inner D (axes t (i,true) 2) (axes t (i,true) 3)) :
    Inside D t i := ⟨h',h⟩

theorem axes_lower (a : Pair) (h : Inside D t a.1) :
    inner D (axes t a 0) (axes t a 1) := by
  obtain ⟨i,b⟩ := a
  cases b
  · exact h.1
  · exact h.2

theorem bound_of_angle (h : Representative D p) (ht : t ∈ D.blocks)
    (hu : ∀ x y, inner D x y → X p x y ≤ 32)
    (hs : ∀ a : Pair, Inside D t a.1 → angleAt p (axes t a) ≤ Real.pi-1/200) :
    1/3000 < A p t ^ 2 := by
  have H (i : Fin 3) : angleAt p (axes t (i,true)) ≤ Real.pi-1/200 := by
    let s := axes t (i,true)
    have hin : Function.Injective s := axes_inj (D.simple t ht) _
    have hg (j k : Fin 4) (ne : j ≠ k) := X_ge h (hin.ne ne)
    have hi (j k : Fin 4) (ne : j ≠ k) (hr : ¬rim D (s j) (s k)) :
        inner D (s j) (s k) :=
      ⟨hin.ne ne,⟨t,ht,axes_mem t _ j,axes_mem t _ k⟩,hr⟩
    change angleAt p s ≤ _
    by_cases h01 : rim D (s 0) (s 1)
    · have h1 := h.2.1 _ _ (hin.ne (show (0:Fin 4) ≠ 1 by decide))
      rw [if_pos h01] at h1
      rw [angleAt,h1,Gram.angle_zero _ _ _ _ _ (hg _ _ (by decide)) (hg _ _ (by decide))
        (hg _ _ (by decide)) (hg _ _ (by decide))]
      linarith only [Real.pi_gt_three]
    have h0 := hi 0 1 (by decide) h01
    by_cases h23 : rim D (s 2) (s 3)
    · have h1 := h.2.1 _ _ (hin.ne (show (2:Fin 4) ≠ 3 by decide))
      rw [if_pos h23] at h1
      have hh := delta_eq_sq h s
      rw [h1] at hh
      rw [angleAt,h1]
      exact Gram.rim_angle (hg _ _ (by decide)) (hg _ _ (by decide)) (hg _ _ (by decide))
        (hg _ _ (by decide)) (hg _ _ (by decide)) (hu _ _ h0) (hh.symm ▸ sq_nonneg _)
    exact hs (i,true) (axes_inner i h0 (hi 2 3 (by decide) h23))
  apply determinant_bound h ht
  · exact H 0
  · have hh := H 1
    change Gram.angle (X p (t 3) (t 1)) (X p (t 3) (t 0)) (X p (t 3) (t 2))
      (X p (t 1) (t 0)) (X p (t 1) (t 2)) (X p (t 0) (t 2)) ≤ _ at hh
    rw [X_eq p (t 3) (t 1),Gram.angle_swap_root] at hh
    exact hh
  · exact H 2

end CFMP7.Ball

