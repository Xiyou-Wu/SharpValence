import Lean_Code.Proofs.Cover.Trunc

/-! A moving integration limit clamped to a fixed interval. After
rescaling to [0,1] the integrand contributes a continuous average.
Only the length factor needs to be differentiated. -/
noncomputable section
namespace CFMPA.Density.Flux
open Set MeasureTheory Filter Topology
open scoped Classical

private theorem trunc_deriv {h : ℝ → ℝ} {d l r : ℝ} (hd : HasDerivAt h d 0)
    (hlr : l ≤ r) (ha : h 0 ≠ l) (hb : h 0 ≠ r) :
    HasDerivAt (fun t => trunc l r (h t)) (if h 0 ∈ Ioo l r then d else 0) 0 := by
  rcases ha.lt_or_gt with lo|hi
  · rw [if_neg (show h 0 ∉ Ioo l r from fun e => (lo.not_ge e.1.le))]
    apply (hasDerivAt_const _ l).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds lo)] with t ht
    exact max_eq_left ((min_le_right _ _).trans (le_of_lt ht))
  rcases hb.lt_or_gt with low|high
  · rw [if_pos (show h 0 ∈ Ioo l r from ⟨hi,low⟩)]
    apply hd.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (Ioo_mem_nhds hi low)] with t ht
    rw [trunc,min_eq_right ht.2.le,max_eq_right ht.1.le]
  · rw [if_neg (show h 0 ∉ Ioo l r from fun e => (high.not_ge e.2.le))]
    apply (hasDerivAt_const _ r).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds high)] with t ht
    rw [trunc,min_eq_left (le_of_lt ht),max_eq_right hlr]

private theorem trunc_slope {h d : ℝ → ℝ} {D t : ℝ} (l r : ℝ)
    (hd : ∀ s, HasDerivAt h (d s) s)
    (hb : ∀ s ∈ Icc (-1:ℝ) 1, ‖d s‖ ≤ D) (ht : t ∈ Icc (-1:ℝ) 1) (hne : t ≠ 0) :
    ‖slope (fun s => trunc l r (h s)) 0 t‖ ≤ D := by
  have hh : ‖h t - h 0‖ ≤ D * ‖t - 0‖ :=
    (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hd s).differentiableAt)
      (fun s hs => by rw [(hd s).deriv]; exact hb s hs) (by norm_num) ht
  rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  apply le_trans _ hh
  simp only [trunc,Real.norm_eq_abs]
  rw [max_comm l,max_comm l]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [min_comm r,min_comm r]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

private theorem varying_product (K : Set Slice) (hK : IsCompact K)
    (b A : ℝ → Slice → ℝ) (bc : Continuous (Function.uncurry b))
    (Ac : Continuous (Function.uncurry A)) (d : Slice → ℝ)
    (hd : ∀ᵐ y ∂MeasureTheory.volume.restrict K, HasDerivAt (fun t => b t y) (d y) 0)
    (D : ℝ) (hb : ∀ y ∈ K, ∀ t ∈ Icc (-1:ℝ) 1, t ≠ 0 →
      ‖slope (fun s => b s y) 0 t‖ ≤ D) :
    HasDerivAt (fun t => ∫ y in K, A t y * (b t y - b 0 y))
      (∫ y in K, A 0 y * d y) 0 := by
  let F : ℝ → Slice → ℝ := fun t y => A t y * slope (fun s => b s y) 0 t
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn Ac.continuousOn
  rw [hasDerivAt_iff_tendsto_slope]
  have eq : slope (fun t => ∫ y in K, A t y * (b t y - b 0 y)) 0 =
      fun t => ∫ y in K, F t y := by
    funext t
    simp only [F,slope_def_field,sub_self,mul_zero,integral_zero,sub_zero,← mul_div_assoc,integral_div]
  rw [eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M * D)
  · refine Eventually.of_forall fun t => Continuous.aestronglyMeasurable ?_
    simp only [F,slope_def_field]
    exact (Ac.uncurry_left t).mul (((bc.uncurry_left t).sub (bc.uncurry_left 0)).div_const _)
  · have hh : Icc (-1:ℝ) 1 ∈ 𝓝[≠] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hh,self_mem_nhdsWithin] with t ht hne
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    simp only [F,norm_mul]
    exact mul_le_mul (hM (t,y) ⟨ht,hy⟩) (hb y hy t ht hne) (norm_nonneg _)
      ((norm_nonneg _).trans (hM (t,y) ⟨ht,hy⟩))
  · exact integrableOn_const hK.measure_lt_top.ne enorm_ne_top
  · filter_upwards [hd] with y hy
    exact ((Ac.uncurry_right y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hasDerivAt_iff_tendsto_slope.mp hy)
theorem moving_integral (K : Set Slice) (hK : IsCompact K)
    (l r : Slice → ℝ) (hl : Continuous l) (hr : Continuous r)
    (hlr : ∀ y ∈ K, l y ≤ r y)
    (h d : ℝ → Slice → ℝ)
    (hc : Continuous (Function.uncurry h)) (dc : Continuous (Function.uncurry d))
    (hd : ∀ t y, HasDerivAt (fun z => h z y) (d t y) t)
    (hf : ∀ᵐ y ∂(MeasureTheory.volume.restrict K), h 0 y ≠ l y ∧ h 0 y ≠ r y)
    (f : ℝ → Slice → ℝ → ℝ)
    (fc : Continuous (fun p : ℝ × Slice × ℝ => f p.1 p.2.1 p.2.2)) :
    HasDerivAt (fun t => ∫ y in K, ∫ z in
      trunc (l y) (r y) (h 0 y)..trunc (l y) (r y) (h t y), f t y z)
      (∫ y in K, if h 0 y ∈ Ioo (l y) (r y) then f 0 y (h 0 y) * d 0 y else 0) 0 :=
  by
  let b := fun t y => trunc (l y) (r y) (h t y)
  let A := fun t y => ∫ s in (0:ℝ)..1, f t y ((b t y - b 0 y)*s+b 0 y)
  have bc : Continuous (Function.uncurry b) :=
    (hl.comp continuous_snd).max ((hr.comp continuous_snd).min hc)
  have Ac : Continuous (Function.uncurry A) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × Slice => fun s => f p.1 p.2 ((b p.1 p.2 - b 0 p.2)*s+b 0 p.2)) ?_ 0 1
    have hc0 : Continuous (fun p : (ℝ × Slice) × ℝ => b 0 p.1.2) := (bc.uncurry_left 0).comp (continuous_snd.comp (continuous_fst (Y := ℝ)))
    exact fc.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
       ((((bc.comp continuous_fst).sub hc0).mul continuous_snd).add hc0)))
  have he (t : ℝ) (y : Slice) :
      (∫ z in b 0 y..b t y, f t y z) = A t y * (b t y - b 0 y) := by
    simpa only [A,smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,mul_comm (b t y - b 0 y) (∫ s in (0:ℝ)..1, _)]
      using (intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1)
        (f t y) (b t y - b 0 y) (b 0 y)).symm
  let d' := fun y => if h 0 y ∈ Ioo (l y) (r y) then d 0 y else 0
  have he' (y : Slice) : (if h 0 y ∈ Ioo (l y) (r y) then f 0 y (h 0 y) * d 0 y else 0) =
      A 0 y * d' y := by
    by_cases hy : h 0 y ∈ Ioo (l y) (r y)
    · have heq : b 0 y = h 0 y := by simp only [b,trunc,min_eq_right hy.2.le,max_eq_right hy.1.le]
      simp only [d', if_pos hy]; simp [A,heq]
    simp only [d', if_neg hy, mul_zero]
  change HasDerivAt (fun t => ∫ y in K, ∫ z in b 0 y..b t y, f t y z) _ 0
  simp only [he,he']
  obtain ⟨D,hD⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn dc.continuousOn
  apply varying_product K hK b A bc Ac d' _ D
  · intro y hy t ht hne
    exact trunc_slope (d := fun s => d s y) _ _ (fun s => hd s y)
      (fun s hs => hD (s,y) ⟨hs,hy⟩) ht hne
  · filter_upwards [hf,ae_restrict_mem hK.measurableSet] with y hy hmem
    exact trunc_deriv (hd 0 y) (hlr _ hmem) hy.1 hy.2
end CFMPA.Density.Flux
