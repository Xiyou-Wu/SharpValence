import Lean_Code.Foundations.Combinatorics.HingeBody

/-! The initial simplex is homeomorphic to the closed unit ball of the
    specified sup-norm space, by explicit radial normalization. -/
noncomputable section
namespace CFMP7.Combinatorics.Initial
open Ball Hinge

def gauge (v : V3) := max (v 0 + v 1 + v 2) (max (-v 0) (max (-v 1) (-v 2)))

theorem gauge_le (v : V3) (a : ℝ) :
    gauge v ≤ a ↔ v 0 + v 1 + v 2 ≤ a ∧ -v 0 ≤ a ∧ -v 1 ≤ a ∧ -v 2 ≤ a := by
  simp [gauge]

theorem gauge_pos {v : V3} (h : v ≠ 0) : 0 < gauge v := by
  by_contra! hn
  obtain ⟨a,b,c,d⟩ := (gauge_le _ _).mp hn
  apply h
  funext i
  fin_cases i <;> simp <;> linarith

theorem gauge_nonneg (v : V3) : 0 ≤ gauge v := by
  by_cases h : v = 0
  · simp [h,gauge]
  · exact (gauge_pos h).le

theorem gauge_bound (v : V3) : gauge v ≤ 3 * ‖v‖ := by
  have H (i : Fin 3) : -‖v‖ ≤ v i ∧ v i ≤ ‖v‖ :=
    abs_le.mp (norm_le_pi_norm v i)
  apply (gauge_le _ _).mpr
  obtain ⟨a,b⟩ := H 0
  obtain ⟨d,e⟩ := H 1
  obtain ⟨f,g⟩ := H 2
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem gauge_smul (v : V3) (r : ℝ) (hr : 0 ≤ r) : gauge (r • v) = r * gauge v := by
  simp only [gauge,Pi.smul_apply,smul_eq_mul,mul_add,mul_neg,mul_max_of_nonneg _ _ hr]

def radial (v : V3) := (gauge v / ‖v‖) • v

theorem radial_norm (v : V3) : ‖radial v‖ = gauge v := by
  by_cases h : v = 0
  · simp [h,gauge,radial]
  · rw [radial,norm_smul,Real.norm_of_nonneg (div_nonneg (gauge_nonneg v) (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

def unradial (v : V3) := (‖v‖ / gauge v) • v

theorem unradial_gauge (v : V3) : gauge (unradial v) = ‖v‖ := by
  by_cases h : v = 0
  · simp [h,gauge,unradial]
  · rw [unradial,gauge_smul _ _ (div_nonneg (norm_nonneg v) (gauge_nonneg v)),
      div_mul_cancel₀ _ (gauge_pos h).ne']

theorem unradial_radial (v : V3) : unradial (radial v) = v := by
  by_cases h : v = 0
  · simp [h,radial,unradial]
  have hg := gauge_pos h
  have hn := norm_pos_iff.mpr h
  rw [unradial,radial_norm,radial,gauge_smul _ _ (by positivity),smul_smul,
    show gauge v / (gauge v / ‖v‖ * gauge v) * (gauge v / ‖v‖) = 1 by field_simp,one_smul]

theorem radial_unradial (v : V3) : radial (unradial v) = v := by
  by_cases h : v = 0
  · simp [h,radial,unradial]
  have hg := gauge_pos h
  have hn := norm_pos_iff.mpr h
  rw [radial,unradial_gauge,unradial,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul,
    show ‖v‖ / (‖v‖ / gauge v * ‖v‖) * (‖v‖ / gauge v) = 1 by field_simp,one_smul]

theorem radial_cont : Continuous radial := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases h : v = 0
  · subst v
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/3,by positivity,?_⟩
    intro w hw
    rw [show radial 0 = 0 by simp [radial],dist_zero_right,radial_norm]
    rw [dist_zero_right] at hw
    linarith [gauge_bound w]
  · have hc : Continuous gauge := by unfold gauge; fun_prop
    exact (hc.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr h)).smul
      continuousAt_id

def center (w : Δ) : V3 := ![4*w.val 0-1,4*w.val 1-1,4*w.val 2-1]
theorem center_bound (w : Δ) : gauge (center w) ≤ 1 := by
  apply (gauge_le _ _).mpr
  have hh := w.property.2
  rw [Fin.sum_univ_four] at hh
  simp [center]
  exact ⟨by linarith [w.property.1 3],by linarith [w.property.1 0],
    by linarith [w.property.1 1],by linarith [w.property.1 2]⟩

def expand (v : V3) (hv : gauge v ≤ 1) : Δ :=
  ⟨![(1+v 0)/4,(1+v 1)/4,(1+v 2)/4,(1-v 0-v 1-v 2)/4],by
    obtain ⟨a,b,c,d⟩ := (gauge_le _ _).mp hv
    constructor
    · intro i
      fin_cases i <;> simp <;> linarith
    · rw [Fin.sum_univ_four]
      simp
      ring⟩

theorem expand_left (w : Δ) (h) : expand (center w) h = w := by
  have hh := w.property.2
  rw [Fin.sum_univ_four] at hh
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [expand,center]
  all_goals linarith

theorem expand_right (v : V3) (h) : center (expand v h) = v := by
  funext i
  fin_cases i <;> simp [expand,center]
  all_goals ring

def box : Δ ≃ ↥(Metric.closedBall (0 : V3) 1) where
  toFun w := ⟨radial (center w),by
    rw [Metric.mem_closedBall,dist_zero_right,radial_norm]
    exact center_bound w⟩
  invFun v := expand (unradial v.val) (by
    rw [unradial_gauge]
    have h := v.property
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact h)
  left_inv w := by
    change expand (unradial (radial (center w))) _ = _
    generalize_proofs hp
    revert hp
    rw [unradial_radial]
    exact expand_left w
  right_inv v := Subtype.ext (by
    change radial (center (expand _ _)) = _
    rw [expand_right,radial_unradial])

def homeo : Δ ≃ₜ ↥(Metric.closedBall (0 : V3) 1) := by
  have hc : Continuous center := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_const.mul (cont_coord 0)).sub continuous_const
    · exact (continuous_const.mul (cont_coord 1)).sub continuous_const
    · exact (continuous_const.mul (cont_coord 2)).sub continuous_const
  have hb : Continuous box := (radial_cont.comp hc).subtype_mk _
  exact hb.homeoOfEquivCompactToT2


theorem single {V : Type} [Fintype V] {D : Ball.Complex V} {t : Tet V}
    (hb : D.blocks = {t}) :
    Nonempty (↥(body D) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) := by
  have ht : t ∈ D.blocks := by rw [hb]; exact Finset.mem_singleton_self _
  let f : Δ → ↥(body D) := fun w => ⟨cell t w,cell_mem ht w⟩
  have hi : Function.Injective f := fun _ _ he =>
    cell_inj (D.simple _ ht) (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    obtain ⟨hn,hs,s,h,hh⟩ := hv
    rw [hb,Finset.mem_singleton] at h
    subst s
    obtain ⟨w,hw⟩ := in_cell (D.simple _ ht) hn hs hh
    exact ⟨w,Subtype.ext hw⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  have hc : Continuous e := (cell_cont t).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2.symm.trans homeo⟩

end CFMP7.Combinatorics.Initial

