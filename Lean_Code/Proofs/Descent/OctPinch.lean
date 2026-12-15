import Lean_Code.Proofs.Descent.OctOpening

/-! R2 line 116. The original truncated edge interval collapses to
its signed coordinate vertex as the truncation level reaches one
half. The six omitted points do not contribute to the integral. -/
noncomputable section
namespace CFMPA.Oct.Opening
open CFMPA.Density CFMP7 CFMP7.Realization CFMP7.Spec Set Real MeasureTheory Filter Topology
open scoped unitInterval Classical

theorem collapsed {i j : Idx} (ne : i ≠ j) (y : Param) :
    y ∈ oct ∧ (∀ k, k ≠ i → k ≠ j → wt y k = 0) ↔ y = tip (Glue.index i j) := by
  constructor
  · rintro ⟨hy,h⟩
    have e : wt y i + wt y j = 1 := by
      have hh : ∀ k, wt y k = (if k = i then wt y i else 0) + (if k = j then wt y j else 0) := by
        intro k
        by_cases hi : k = i
        · subst k;simp [ne]
        by_cases hj : k = j
        · subst k;simp [ne.symm]
        simp [hi,hj,h k hi hj]
      calc
        _ = ∑ k, ((if k = i then wt y i else 0) + (if k = j then wt y j else 0)) := by
          simp [Finset.sum_add_distrib]
        _ = _ := by simp only [← hh,total]
    have hi := ((wt_mem _).mp hy i).2
    have hj := ((wt_mem _).mp hy j).2
    apply wt_injective
    funext k
    rw [tip_pair _ _ ne]
    split
    · next hk => rcases hk with rfl|rfl <;> linarith
    · next hk => exact h k (Ne.symm (not_or.mp hk).1) (Ne.symm (not_or.mp hk).2)
  rintro rfl
  refine ⟨tip_mem _,fun k hi hj => ?_⟩
  rw [tip_pair _ _ ne,if_neg (not_or.mpr ⟨hi.symm,hj.symm⟩)]

def endPoint (i j : Idx) (t : ℝ) : Vec :=
  fun k => (cosh t + 1)⁻¹ * ((if k = i then cosh t else 0) + (if k = j then 1 else 0))

theorem endPoint_corner {i j : Idx} (ne : i ≠ j) {t : ℝ} (ht : 0 < t) :
    endPoint i j t = Realization.corner (reg t ht) i j := by
  funext k
  simp [endPoint,Realization.corner,Realization.ray,scale,edge,reg,shape,ne]

theorem endPoint_cont (i j : Idx) : Continuous (endPoint i j) := by
  apply continuous_pi
  intro k
  have hn (t : ℝ) : cosh t + 1 ≠ 0 := (add_pos (cosh_pos _) one_pos).ne'
  unfold endPoint
  split_ifs <;> fun_prop (disch := exact hn)

theorem endPoint_tip {i j : Idx} (ne : i ≠ j) : endPoint i j 0 = wt (tip (Glue.index i j)) := by
  funext k
  rw [endPoint,tip_pair _ _ ne,cosh_zero]
  by_cases hi : k = i
  · subst k; norm_num [ne]
  by_cases hj : k = j
  · subst k; norm_num [ne.symm]
  simp [hi,hj,Ne.symm hi,Ne.symm hj]

theorem pinch {i j : Idx} (ne : i ≠ j) (s : I) :
    Tendsto (fun t : ℝ => body ((1-s.val) • endPoint i j t + s.val • endPoint j i t))
      (𝓝[>] 0) (𝓝 (tip (Glue.index i j))) := by
  let f (t : ℝ) := (1-s.val) • endPoint i j t + s.val • endPoint j i t
  have hc : Continuous f :=
    (continuous_const.smul (endPoint_cont i j)).add (continuous_const.smul (endPoint_cont j i))
  have hb : Continuous body := continuous_const.add (lin.continuous.comp
    (continuous_pi fun k => continuous_apply k.succ))
  have e : body (f 0) = tip (Glue.index i j) := by
    unfold f
    rw [endPoint_tip ne,endPoint_tip ne.symm,Glue.index_symm j i,
      ← add_smul,sub_add_cancel,one_smul,body_wt]
  have h := (hb.comp hc).continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt,Function.comp_apply,e] at h
  exact h

theorem solid_volume :
    (∫ y in {y ∈ oct | prod y y < 1}, rho y) = v8 := by
  rw [v8_eq]
  apply setIntegral_congr_set
  have h : ∀ᵐ y : Param, y ∉ range tip := by
    exact ae_iff.mpr (by simpa using (finite_range tip).measure_zero (volume : Measure Param))
  filter_upwards [h] with y hy
  exact propext ⟨fun h => h.1,fun h => ⟨h,norm_lt h (fun u e => hy ⟨u,e⟩)⟩⟩

theorem total_volume {T : Type} [Fintype T] (P : Pairing T) :
    openedVolume P = ∑ _t : T, ∫ y in {y ∈ oct | prod y y < 1}, rho y := by
  simp [opened_volume,solid_volume]

end CFMPA.Oct.Opening
