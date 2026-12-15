import Lean_Code.Proofs.Global.Angle
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace CFMPA.Local
open CFMPA.Global Set Filter Topology

/-- The outstanding differential statement, solely on the open ordinary locus. -/
def OrdinaryDerivative : Prop :=
  ∀ L v : Fin 6 → ℝ, (∀ i, 0 < L i) → (∀ i, angle L i ∈ Set.Ioo 0 Real.pi) →
    v ≠ 0 → ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun t : ℝ => ∑ i, v i * angle (L + t • v) i) d 0

private theorem next_larger {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : 0 < d) (hf : HasDerivAt f d a) : ∃ t ∈ Ioo a b, f a < f t := by
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2.eventually (show ∀ᶠ r in 𝓝 d, 0 < r from Ioi_mem_nhds hd)
  obtain ⟨t, hlt, hsl⟩ := ((show ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b from Ioo_mem_nhdsGT hab).and he).exists
  rw [slope_def_field] at hsl
  exact ⟨t, hlt, sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hlt.1)).mp hsl)⟩

/-- No finiteness of exceptional *times* is required, only of their values.
Any decrease would have to cross a nonexceptional level for the last time. -/
theorem grow_of_finite_exceptional_values {f : ℝ → ℝ} {s : Set ℝ}
    (hc : Continuous f) (hs : s.Finite)
    (h0 : ∃ d, 0 < d ∧ HasDerivAt f d 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ∉ s → ∃ d, 0 < d ∧ HasDerivAt f d t) :
    f 0 < f 1 := by
  obtain ⟨d,hd,hf⟩ := h0
  obtain ⟨a,ha,ha'⟩ := next_larger zero_lt_one hd hf
  by_contra! hle
  obtain ⟨c,hc',hcs⟩ := Set.not_subset.mp
    (show ¬ Ioo (f 1) (f a) ⊆ s from fun hsub =>
      Ioo_infinite (hle.trans_lt ha') (hs.subset hsub))
  have hex : (Icc a 1 ∩ f ⁻¹' {c}).Nonempty := by
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' ha.2.le hc.continuousOn
      (show c ∈ Icc (f 1) (f a) from ⟨hc'.1.le,hc'.2.le⟩)
    exact ⟨t,ht,ht'⟩
  obtain ⟨t,ht,hmax⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hc)).exists_isMaxOn
    hex continuous_id.continuousOn
  have he : f t = c := ht.2
  have ht1 := ht.1.2.lt_of_ne (by intro ht; rw [ht] at he; exact hc'.1.ne he)
  obtain ⟨e,he',hf'⟩ := h t ⟨ha.1.le.trans ht.1.1,ht.1.2⟩ (by rwa [he])
  obtain ⟨u,hu,hu'⟩ := next_larger ht1 he' hf'
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hu.2.le hc.continuousOn
    (show c ∈ Icc (f 1) (f u) from ⟨hc'.1.le, he ▸ hu'.le⟩)
  exact (hu.1.trans_le hv.1).not_ge (hmax (a := v)
    ⟨⟨ht.1.1.trans (hu.1.le.trans hv.1),hv.2⟩,hv'⟩)

open CFMP7 Real
abbrev Six := Fin 6 → ℝ

/-- Minus the determinant, in the unpermuted slot order. -/
def disc (x : Six) := Gram.delta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxHeartbeats 800000 in
theorem disc_perm (x : Six) (i : Fin 6) :
    disc (x ∘ Slot.perm (Flags.pick i)) = disc x := by
  let row : Fin 6 → Fin 6 → Fin 6 := ![
    ![0,1,2,3,4,5], ![1,2,0,5,3,4], ![2,0,1,4,5,3],
    ![3,0,4,1,5,2], ![4,3,0,5,2,1], ![5,1,3,2,4,0]]
  have tab : ∀ i j, Slot.perm (Flags.pick i) j = row i j := by decide
  rw [show Slot.perm (Flags.pick i) = row i from funext (tab i)]
  fin_cases i <;> simp [disc, row, Gram.delta] <;> ring

theorem interior_iff {a b c d e f : ℝ} (ha : 1 < a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    Gram.angle a b c d e f ∈ Ioo 0 π ↔ 0 < Gram.delta a b c d e f := by
  refine ⟨fun h => ?_, Gram.angle_mem ha hb hc hd he⟩
  have hp := mul_pos (Gram.face_pos ha.le hb hd) (Gram.face_pos ha.le hc he)
  have hr := Real.sqrt_pos.mpr hp
  have h₁ := (lt_div_iff₀ hr).mp (Real.arccos_lt_pi.mp h.2)
  have h₂ := (div_lt_iff₀ hr).mp (Real.arccos_pos.mp h.1)
  have hm := mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  apply pos_of_mul_pos_right _ (show 0 ≤ a^2-1 by nlinarith)
  rw [← Gram.gram]
  nlinarith only [hm, Real.sq_sqrt hp.le]

theorem cosh_gt {x : ℝ} (h : 0 < x) : 1 < Real.cosh x := by
  have hs : 0 < Real.sinh x := by
    rw [Real.sinh_eq]
    exact half_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  nlinarith only [Real.cosh_sq x, Real.cosh_pos x, sq_pos_of_pos hs]

theorem cosh_ge (x : ℝ) : 1 ≤ Real.cosh x := by
  nlinarith only [Real.cosh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]

theorem angle_iff_disc {x : Six} (hx : ∀ i, 0 < x i) (i : Fin 6) :
    angle x i ∈ Ioo 0 π ↔ 0 < disc (Real.cosh ∘ x) := by
  rw [← disc_perm _ i]
  let v := Real.cosh ∘ x ∘ Slot.perm (Flags.pick i)
  have hv (j) : 1 < v j := cosh_gt (hx _)
  exact interior_iff (hv 0) (hv 1).le (hv 2).le (hv 3).le (hv 4).le

theorem degenerate {x : Six} (hx : ∀ i, 0 < x i)
    (h : ¬ (∀ i, angle x i ∈ Ioo 0 π)) (j : Fin 6) :
    angle x j = 0 ∨ angle x j = π := by
  by_contra! hne
  have hj : angle x j ∈ Ioo 0 π :=
    ⟨(Real.arccos_nonneg _).lt_of_ne hne.1.symm, (Real.arccos_le_pi _).lt_of_ne hne.2⟩
  exact h (fun i => (angle_iff_disc hx i).mpr ((angle_iff_disc hx j).mp hj))

theorem continuous_angle (i : Fin 6) : Continuous (fun x : Six => angle x i) := by
  let g := fun j (x : Six) => Real.cosh (x (Slot.perm (Flags.pick i) j))
  have hg (j) : Continuous (g j) := by unfold g; fun_prop
  have h (j) : ∀ x, 1 ≤ g j x := fun _ => cosh_ge _
  exact Gram.continuous_angle (hg 0) (hg 1) (hg 2) (hg 3) (hg 4) (hg 5)
    (h 0) (h 1) (h 2) (h 3) (h 4)

/-- The only remaining local hypothesis is the ordinary directional derivative.
The terminal point and all intermediate degeneracies are unrestricted. -/
theorem localStrict_of_derivative (hd : OrdinaryDerivative) : LocalStrict := by
  classical
  intro x y hx hy ho hne
  let v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hne.symm
  let L : ℝ → Six := fun t => x + t • v
  have hL : Continuous L := by unfold L; fun_prop
  have hp (t) (ht : t ∈ Icc (0 : ℝ) 1) (i) : 0 < L t i := by
    change 0 < x i + t * (y i - x i)
    rcases ht.1.eq_or_lt with he|hl
    · rw [← he, zero_mul, add_zero]; exact hx i
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (hx i).le, mul_pos hl (hy i)]
  let dot : Six → ℝ := fun w => ∑ i, v i * w i
  let f : ℝ → ℝ := fun t => dot (angle (L t))
  have hf : Continuous f := by
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((continuous_angle i).comp hL)
  have hder (t) (ht : t ∈ Icc (0 : ℝ) 1) (h : ∀ i, angle (L t) i ∈ Ioo 0 π) :
      ∃ d, 0 < d ∧ HasDerivAt f d t := by
    obtain ⟨d,hpos,hd'⟩ := hd _ v (hp t ht) h hv
    refine ⟨d,hpos,?_⟩
    let g : ℝ → ℝ := fun u => dot (angle (L t + u • v))
    have hg : HasDerivAt g d (t - t) := by rw [sub_self]; exact hd'
    have hc := hg.comp (h := fun u => u - t) t ((hasDerivAt_id' t).sub_const t)
    have he : g ∘ (fun u => u - t) = f := by
      ext u
      change dot (angle (x + t • v + (u - t) • v)) = dot (angle (x + u • v))
      rw [add_assoc, ← add_smul, show t + (u - t) = u by ring]
    rw [he, mul_one] at hc
    exact hc
  let levels : (Fin 6 → Bool) → ℝ := fun p => dot (fun i => if p i then π else 0)
  have strict : f 0 < f 1 := by
    refine grow_of_finite_exceptional_values hf (Set.finite_range levels)
      (hder 0 ⟨le_rfl,zero_le_one⟩ (by simpa [L] using ho)) ?_
    intro t ht hlevel
    apply hder t ht
    by_contra hbad
    apply hlevel
    refine ⟨fun i => decide (angle (L t) i = π),?_⟩
    apply congrArg dot
    ext i
    rcases degenerate (hp t ht) hbad i with h|h
    · simp [h, Real.pi_pos.ne]
    · simp [h]
  simp only [f,dot,L,v,zero_smul,add_zero,one_smul,add_sub_cancel] at strict
  rw [← sub_pos, ← Finset.sum_sub_distrib] at strict
  refine strict.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Pi.sub_apply]
  ring

end CFMPA.Local
