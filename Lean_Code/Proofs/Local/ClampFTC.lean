import Lean_Code.Proofs.Volume.Positive

/-! R2 qua:int, lines 2353–2375. The first fundamental theorem of calculus
on a path with upper clipping. No derivative at a zero angle is used. -/
noncomputable section
namespace CFMPA.Volume
open Set Filter MeasureTheory Real Topology

def cap (x : Six) (t : ℝ) : Six := fun j => min (x j) t
def cut (x : Six) (s t : ℝ) : Six := fun j => max (cap x t j) s
def upperSum (x : Six) (t : ℝ) := ∑ i with t < x i, (G i (diag t) - G i (cap x t))
def mixedSum (x : Six) (s t : ℝ) :=
  ∑ i with t < x i, ∑ j with x j < s, Hessian.mixed i j (cut x s t)

theorem cut_eq (x : Six) {s t : ℝ} (hst : s ≤ t) (j : I) :
    cut x s t j = min t (max s (x j)) := by
  rw [cut,cap,max_min_distrib_right,max_eq_left hst,min_comm,max_comm]

theorem cut_extreme {x : Six} {s t : ℝ} (hst : s ≤ t) {i j : I}
    (hi : t < x i) (hj : x j < s) : Extreme (cut x s t) i j := by
  have H (k) : s ≤ cut x s t k ∧ cut x s t k ≤ t :=
    ⟨le_max_right _ _,max_le (min_le_right _ _) hst⟩
  have hi' : cut x s t i = t := by rw [cut_eq x hst,min_eq_left (hi.le.trans (le_max_right _ _))]
  have hj' : cut x s t j = s := by rw [cut_eq x hst,max_eq_left hj.le,min_eq_right hst]
  exact ⟨fun h => hi.not_ge ((h ▸ hj.le : x i ≤ s).trans hst),
    fun k => (H k).2.trans_eq hi'.symm,fun k => hj'.trans_le (H k).1⟩

private theorem top_deriv (c t : ℝ) :
    HasDerivWithinAt (fun s => min c s) (if t < c then 1 else 0) (Ici t) t := by
  split_ifs with h
  · apply (hasDerivAt_id' t).hasDerivWithinAt.congr_of_eventuallyEq _ (min_eq_right h.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs
    exact min_eq_right (le_of_lt hs)
  apply (hasDerivWithinAt_const t (Ici t) c).congr_of_eventuallyEq _ (min_eq_left (le_of_not_gt h))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact min_eq_left ((le_of_not_gt h).trans hs)

theorem cap_mem {a b : ℝ} {x : Six} (hx : x ∈ Box a b) {t : ℝ} (ht : a ≤ t) :
    cap x t ∈ Box a b := fun i => ⟨le_min (hx i).1 ht,(min_le_left _ _).trans (hx i).2⟩

theorem upper_integrable {x : Six} {a b : ℝ} (hx : x ∈ Box a b) (ha : baseZ ≤ a) (hb : b < 2) :
    IntervalIntegrable (upperSum x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ((hx 0).1.trans (hx 0).2)]
  unfold upperSum; simp only [Finset.sum_filter,IntegrableOn]
  apply integrable_finset_sum
  intro i _
  have hh (t) (ht : t ∈ Icc a b) : cap x t ∈ Box baseZ b :=
    fun j => ⟨ha.trans (cap_mem hx ht.1 j).1,(cap_mem hx ht.1 j).2⟩
  have hc : ContinuousOn (fun t => G i (diag t) - G i (cap x t)) (Icc a b) := by
    have H := (Hessian.DAlong_G hb i).1
    exact (H.comp (f:=diag) (by unfold diag;fun_prop) (fun _ ht _ => ⟨ha.trans ht.1,ht.2⟩)).sub
      (H.comp (f:=cap x) (by unfold cap;fun_prop) fun t ht => hh t ht)
  exact (hc.integrableOn_compact isCompact_Icc).indicator (measurableSet_Iio (a := x i))

theorem upper_ftc (v : ℝ) {x : Six} {a b : ℝ} (hx : x ∈ Box a b)
    (ha : baseZ ≤ a) (hb : b < 2) :
    (∑ i, F v (diag (x i))) / 6 - F v x = ∫ t in a..b, upperSum x t := by
  let f (t : ℝ) := (∑ i, F v (diag (cap x t i))) / 6 - F v (cap x t)
  let d (t : ℝ) (i : I) : ℝ := if t < x i then 1 else 0
  have H := D_F v hb
  have hw (t : ℝ) (ht : a ≤ t) : cap x t ∈ Box baseZ b :=
    fun j => ⟨ha.trans (cap_mem hx ht j).1,(cap_mem hx ht j).2⟩
  have hd (t) (ht : a ≤ t) (i : I) : diag (cap x t i) ∈ Box baseZ b := fun _ => hw t ht i
  have hc : ContinuousOn f (Icc a b) := by
    apply ContinuousOn.sub
    · exact (continuousOn_finset_sum _ (fun i _ =>
        H.1.comp (f := fun t => diag (cap x t i)) (by unfold diag cap;fun_prop)
          (fun t ht => hd t ht.1 i))).div_const _
    exact H.1.comp (f := cap x) (by unfold cap;fun_prop) fun t ht => hw t ht.1
  have hf (t) (ht : t ∈ Ioo a b) : HasDerivWithinAt f (upperSum x t) (Ioi t) t := by
    have h₁ (i : I) : HasDerivWithinAt (fun s => F v (diag (cap x s i)))
        (6 * G i (diag (cap x t i)) * d t i) (Ici t) t := by
      convert H.2 (fun s => diag (cap x s i)) t (diag (d t i)) (hd t ht.1.le i)
        (fun _ => top_deriv _ _) using 1
      symm
      calc
        _ = ∑ _j : I, G i (diag (cap x t i))*d t i :=
          Finset.sum_congr rfl fun j _ => congrArg (· * d t i) (G_diag _ j i)
        _ = _ := by simp [I,mul_assoc]
    have h₂ := H.2 (cap x) t (d t) (hw t ht.1.le) (fun i => top_deriv _ _)
    have h₃ := ((HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _ => h₁ i)).div_const 6).fun_sub h₂
    convert h₃.mono Ioi_subset_Ici_self using 1
    rw [upperSum,Finset.sum_filter,Finset.sum_div,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t < x i
    · rw [if_pos h,show cap x t i = t from min_eq_right h.le]
      simp only [d,if_pos h];ring
    simp [d,h]
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    ((hx 0).1.trans (hx 0).2) hc hf (upper_integrable hx ha hb)]
  have he : cap x b = x := funext fun i => min_eq_left (hx i).2
  have hs : cap x a = diag a := funext fun i => min_eq_right (hx i).1
  unfold f
  rw [he,hs]
  simp [diag]

end CFMPA.Volume
