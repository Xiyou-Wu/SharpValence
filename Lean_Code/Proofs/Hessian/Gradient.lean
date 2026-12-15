import Lean_Code.Proofs.Hessian.Relabel
import Lean_Code.Proofs.Volume.Coordinates

/-! R2 §10: actual mixed derivatives on the positive-angle domain. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMPA.Global CFMPA.Volume

def mixed (i j : I) (x : Six) := fderiv ℝ (G i) x (Pi.single j 1)
theorem gt_recover {β : Six} (h : β ∈ cube) (i : I) : 1 < recover β i := by
  have ht : ∀ j, angle (invLength β) j ∈ Ioo 0 π := by
    rw [invLength_right h]
    exact fun j => ⟨(h j).1,(h j).2.trans (by linarith [pi_pos])⟩
  have hh := recover_block _ (invLength_pos h) ht i
  rw [invLength_right h] at hh
  rw [hh]
  exact ch_gt (invLength_pos h i)

theorem angleZ_diff {x : Six} (h : angleZ x ∈ cube) :
    DifferentiableAt ℝ angleZ x := by
  apply differentiableAt_pi.mpr
  intro i
  have hi : cOf (x i) < 1 := Real.arccos_pos.mp (h i).1
  have hl : -1 < cOf (x i) := Real.arccos_lt_pi.mp ((h i).2.trans (by linarith [pi_pos]))
  exact (Real.differentiableAt_arccos.mpr ⟨hl.ne',hi.ne⟩).comp
    (f := fun z : Six => cOf (z i)) x (by unfold cOf; fun_prop)

theorem G_diff {x : Six} (h : angleZ x ∈ cube) (i : I) : DifferentiableAt ℝ (G i) x := by
  have ha := angleZ_diff h
  have hi := differentiableAt_pi.mp ((invLength_analytic h).differentiableAt.comp x ha) i
  have hs := sin_pos_of_pos_of_lt_pi (h i).1 ((h i).2.trans (by linarith [pi_pos]))
  have hr : DifferentiableAt ℝ (fun y : Six => y i / 2) x := by fun_prop
  have ht := (differentiableAt_pi.mp ha i).sin
  have hinv := ht.inv (show (fun y => sin (angleZ y i)) x ≠ 0 from hs.ne')
  simpa only [G,div_eq_mul_inv,Function.comp_def,Pi.mul_def,Pi.inv_def,Pi.neg_def] using hi.neg.mul (hr.mul hinv)

theorem DAlong_G {b : ℝ} (hb : b < 2) (i : I) : DAlong baseZ b (G i) (mixed i) := by
  refine ⟨fun x hx => (G_diff (angleZ_mem hb hx) i).continuousAt.continuousWithinAt,?_⟩
  intro x t v ht hv
  have he : v = ∑ j, v j • (Pi.single j 1 : Six) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hf := (G_diff (angleZ_mem hb ht) i).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mpr hv)
  convert hf using 1
  calc
    _ = fderiv ℝ (G i) (x t) (∑ j, v j • (Pi.single j 1 : Six)) := by
      simp [mixed, map_sum,mul_comm]
    _ = _ := congrArg _ he.symm

private theorem update_deriv (x : Six) (j : I) :
    HasDerivAt (fun t : ℝ => Function.update x j t) (Pi.single j 1 : Six) (x j) := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases e : i = j
  · subst i
    simpa using hasDerivAt_id' (x j)
  · simpa [Function.update_of_ne e, Pi.single_eq_of_ne e] using
      hasDerivAt_const (x j) (x i)

theorem c_deriv (z : ℝ) : HasDerivAt cOf (z/2) z := by
  convert ((hasDerivAt_id' z).div_const 2).fun_pow 2 using 1
  norm_num
  ring!

theorem dual_at {x : Six} (h : angleZ x ∈ cube) {i j k l m n : Id} (hs : Side i j k l m n) :
    let c := cOf ∘ x
    recover (angleZ x) i = dual (c i) (c j) (c k) (c l) (c m) (c n) := by
  have he (r : I) : cos (angleZ x r) = cOf (x r) :=
    Real.cos_arccos (Real.arccos_lt_pi.mp ((h r).2.trans (by linarith [pi_pos]))).le
      (Real.arccos_pos.mp (h r).1).le
  rw [dual_side h hs]
  simp only [he,Function.comp_apply]

private theorem mixed_of_entry {x : Six} (h : angleZ x ∈ cube) {i j : I} (hne : i ≠ j)
    {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d (cOf (x j)))
    (he : ∀ t, angleZ (Function.update x j t) ∈ cube →
      invLength (angleZ (Function.update x j t)) i = f (cOf t)) :
    mixed i j x = -(d * (x j / 2)) * ((x i / 2) / √(1 - cOf (x i)^2)) := by
  have hu := update_deriv x j
  have hm := (G_diff h i).hasFDerivAt.comp_hasDerivAt_of_eq _ hu (by simp)
  have hc := (hd.comp (x j) (c_deriv _)).neg.mul_const ((x i/2) / √(1 - cOf (x i)^2))
  apply hm.unique
  apply hc.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => Function.update x j t) (𝓝 (x j)) (𝓝 x) := by
    simpa using hu.continuousAt.tendsto
  filter_upwards [((angleZ_diff h).continuousAt.tendsto.comp ht).eventually
    (cube_open.eventually_mem h)] with t h'
  simp only [Function.comp_apply,G,he t h',angleZ,Function.update_of_ne hne,Real.sin_arccos]
  rfl

theorem mixed_adj {x : Six} (h : angleZ x ∈ cube)
    {i j k l m n : Id} (hs : Side i j k l m n) (hne : i ≠ j)
    (hk : k ≠ j) (hl : l ≠ j) (hm : m ≠ j) (hn : n ≠ j)
    (hx : ∀ a, 28/45 ≤ cOf (x a)) (hp : ∀ a, 0 < x a) :
    let c := cOf ∘ x
    mixed i j x = √(c i * c j) / √(detC (c i) (c j) (c k) (c l) (c m) (c n)) *
      cof (c i) (c j) (c k) (c l) (c m) (c n) := by
  let c := cOf ∘ x
  have hu (a) : c a < 1 := Real.arccos_pos.mp (h a).1
  have ht := detC_floor (le_refl (28/45)) (hx i) (hx j) (hx k) (hx l) (hx m) (hx n)
    (hu i).le (hu j).le (hu k).le
  have hv : 0 < 1 - c i^2 := by
    have hh : 28/45 ≤ c i := hx i
    nlinarith [hu i]
  have hd : 1 < dual (c i) (c j) (c k) (c l) (c m) (c n) := by
    rw [← dual_at h hs]
    exact gt_recover h i
  have he := dual_adj hv (face_cos_pos (hx i) (hx j) (hx k))
    (face_cos_pos (hx i) (hx l) (hx m)) (ht.1.trans_le ht.2) hd
  rw [mixed_of_entry h hne he (by
    intro t h'
    rw [invLength, dual_at h' hs]
    simp only [Function.comp_apply,Function.update_self,Function.update_of_ne hne,
      Function.update_of_ne hk,Function.update_of_ne hl,Function.update_of_ne hm,
      Function.update_of_ne hn]; rfl)]
  have heq : √(c i * c j) = x i/2 * (x j/2) := by
    change √((x i/2)^2 * (x j/2)^2) = _
    rw [← mul_pow, sqrt_sq (by have h₁ := hp i; have h₂ := hp j; positivity)]
  dsimp only
  rw [heq]
  change -(-(√(1 - c i^2) / _ * _) * _) * (_ / √(1 - c i^2)) = _
  have hs' := (Real.sqrt_pos.mpr hv).ne'
  field_simp
  ring!

theorem mixed_opp {x : Six} (h : angleZ x ∈ cube)
    {i j k l m n : Id} (hs : Side i k l m n j) (hne : i ≠ j)
    (hk : k ≠ j) (hl : l ≠ j) (hm : m ≠ j) (hn : n ≠ j)
    (hx : ∀ a, 28/45 ≤ cOf (x a)) (hp : ∀ a, 0 < x a) :
    let c := cOf ∘ x
    mixed i j x = -(√(c i * c j) / √(detC (c i) (c k) (c l) (c m) (c n) (c j))) := by
  let c := cOf ∘ x
  have hu (a) : c a < 1 := Real.arccos_pos.mp (h a).1
  have ht := detC_floor (le_refl (28/45)) (hx i) (hx k) (hx l) (hx m) (hx n) (hx j)
    (hu i).le (hu k).le (hu l).le
  have hv : 0 < 1 - c i^2 := by
    have hh : 28/45 ≤ c i := hx i
    nlinarith [hu i]
  have hd : 1 < dual (c i) (c k) (c l) (c m) (c n) (c j) := by
    rw [← dual_at h hs]
    exact gt_recover h i
  have he := dual_opp hv (face_cos_pos (hx i) (hx k) (hx l))
    (face_cos_pos (hx i) (hx m) (hx n)) (ht.1.trans_le ht.2) hd
  rw [mixed_of_entry h hne he (by
    intro t h'
    rw [invLength, dual_at h' hs]
    simp only [Function.comp_apply,Function.update_self,Function.update_of_ne hne,
      Function.update_of_ne hk,Function.update_of_ne hl,Function.update_of_ne hm,
      Function.update_of_ne hn]; rfl)]
  have heq : √(c i * c j) = x i/2 * (x j/2) := by
    change √((x i/2)^2 * (x j/2)^2) = _
    rw [← mul_pow, sqrt_sq (by have h₁ := hp i; have h₂ := hp j; positivity)]
  dsimp only
  rw [heq]
  change -(√(1 - c i^2) / _ * _) * (_ / √(1 - c i^2)) = _
  have hs' := (Real.sqrt_pos.mpr hv).ne'
  field_simp
  ring!

theorem gram_mixed {b : ℝ} (hb : b < 2) : GramMixedAt b mixed := by
  intro x hx i j he
  have h := angleZ_mem hb hx
  have hc (a) : 28/45 ≤ cOf (x a) :=
    (cOf_bounds (show x a ∈ Icc baseZ 2 from ⟨(hx a).1,(hx a).2.trans hb.le⟩)).1
  have hp (a) := baseZ_pos.trans_le (hx a).1
  obtain ⟨r, hr, h0, hr'⟩ := relabel i j he.1
  have ne (a) (hn : a ≠ 0) : r a ≠ j := by rw [← h0]; exact r.injective.ne hn
  refine ⟨r,hr,h0,?_⟩
  dsimp only
  split_ifs at hr' ⊢
  · refine ⟨hr'.1,?_⟩
    rw [mixed_opp h hr'.2 he.1 (ne 1 (by decide)) (ne 3 (by decide))
      (ne 2 (by decide)) (ne 4 (by decide)) hc hp]
    simp only [hr'.1,h0,Function.comp_apply]
    rw [swap_opp_det,mul_comm (cOf (x i))]
  · refine ⟨hr'.1,?_⟩
    rw [mixed_adj h hr'.2 he.1 (ne 2 (by decide)) (ne 3 (by decide))
      (ne 5 (by decide)) (ne 4 (by decide)) hc hp]
    simp only [hr'.1,h0,Function.comp_apply]
    rw [swap_adj_det,swap_adj_cof,mul_comm (cOf (x i))]

end CFMPA.Hessian
