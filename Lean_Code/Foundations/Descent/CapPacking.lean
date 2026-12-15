import Lean_Code.Foundations.Descent.IdealCover

/-! Any separated family on the sphere has square summable radii.
Using six coordinate patches keeps us in ordinary Lebesgue measure. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec MeasureTheory
noncomputable section

private def patch (u : Space) (a : Fin 3 × Bool) : Prop :=
  if a.2 then 1/2 ≤ u a.1 else u a.1 ≤ -(1/2)

private theorem patch_exists {u : Space} (hu : ∑ j, (u j)^2 = 1) :
    ∃ a, patch u a := by
  by_contra! h
  have sm (i : Fin 3) : (u i)^2 < (1/2 : ℝ)^2 :=
    sq_lt_sq' (lt_of_not_ge (h (i,false))) (lt_of_not_ge (h (i,true)))
  rw [Fin.sum_univ_three] at hu
  linarith [sm 0, sm 1, sm 2]

private def box (k : Fin 3) (u : Space) (r : ℝ) : Set Space :=
  Set.univ.pi (fun j => if j = k then Set.Icc (0:ℝ) 1 else Set.Icc (u j) (u j+r/100))

private theorem box_measure (k : Fin 3) (u : Space) {r : ℝ} (hr : 0 < r) :
    volume.real (box k u r) = (r/100)^2 := by
  rw [box, Measure.real, volume_pi,Measure.pi_pi,ENNReal.toReal_prod]
  fin_cases k <;> simp +decide [Fin.prod_univ_three, Real.volume_Icc, ENNReal.toReal_ofReal
    (by positivity : 0 ≤ r/100), pow_two]

private theorem box_measurable (k : Fin 3) (u : Space) (r : ℝ) :
    MeasurableSet (box k u r) := by
  apply MeasurableSet.pi (Set.to_countable _)
  intro j _
  split <;> exact measurableSet_Icc

private theorem box_subset (k : Fin 3) {u : Space} {r : ℝ} (hr : r ≤ 1)
    (hu : ∑ j, (u j)^2 = 1) :
    box k u r ⊆ Set.Icc (fun _ => -2) (fun _ => 2) := by
  intro x hx
  have bd (j : Fin 3) : -2 ≤ x j ∧ x j ≤ 2 := by
    have H := hx j (Set.mem_univ _)
    obtain ⟨hl,hh⟩ := abs_le.mp (unit_bounds hu j)
    dsimp only at H
    split at H <;> obtain ⟨l,r'⟩ := H <;> constructor <;> linarith
  exact ⟨fun j => (bd j).1,fun j => (bd j).2⟩

private theorem box_disjoint {a : Fin 3 × Bool} {u v : Space} {r s : ℝ}
    (hu : ∑ j, (u j)^2 = 1) (hv : ∑ j, (v j)^2 = 1)
    (pu : patch u a) (pv : patch v a) (hr : 0 < r) (hs : 0 < s)
    (h : r^2 + s^2 ≤ chordSq u v) : Disjoint (box a.1 u r) (box a.1 v s) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  let k := a.1
  let t := (r+s)/100
  have ht : 0 < t := by unfold t; positivity
  have sm (i : Fin 3) (hi : i ≠ k) : |u i - v i| ≤ t := by
    have h1 := hx i (Set.mem_univ _)
    have h2 := hy i (Set.mem_univ _)
    simp only [show i ≠ a.1 from hi, if_false] at h1 h2
    unfold t
    exact abs_le.mpr ⟨by linarith [h1.2,h2.1],by linarith [h1.1,h2.2]⟩
  let f (i : Fin 3) := if i = k then 0 else (u i)^2 - (v i)^2
  have sf (i : Fin 3) : |f i| ≤ 2*t := by
    unfold f
    split
    · rw [abs_zero]; positivity
    · next hi =>
      rw [sq_sub_sq, abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (by linarith [unit_bounds hu i,unit_bounds hv i]))
        (sm i hi) (abs_nonneg _) (by norm_num)
  have he : ∑ i, f i = (v k)^2 - (u k)^2 := by
    have add (i : Fin 3) : f i = ((u i)^2 - (v i)^2) -
        (if i = k then (u i)^2 - (v i)^2 else 0) := by unfold f; split <;> simp
    simp only [add,Finset.sum_sub_distrib,hu,hv,Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have sum : |(v k)^2 - (u k)^2| ≤ 6*t := by
    rw [← he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Fin.sum_univ_three]
    linarith [sf 0,sf 1,sf 2]
  have low : 1 ≤ |v k + u k| := by
    unfold k
    unfold patch at pu pv
    split at pu
    · rename_i ha
      rw [if_pos ha] at pv
      linarith [le_abs_self (v a.1 + u a.1)]
    · rename_i ha
      rw [if_neg ha] at pv
      linarith [neg_le_abs (v a.1 + u a.1)]
  have all (i : Fin 3) : (u i - v i)^2 ≤ (6*t)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by positivity : 0 < 6*t)]
    by_cases hi : i = k
    · subst i
      rw [abs_sub_comm, ← one_mul |v k - u k|]
      apply (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans
      rw [← abs_mul,← sq_sub_sq]
      exact sum
    · exact (sm i hi).trans (by linarith)
  rw [chordSq,Fin.sum_univ_three] at h
  have ne : r^2+s^2 ≤ 3*(6*t)^2 := by linarith [all 0,all 1,all 2]
  unfold t at ne
  nlinarith [sq_nonneg (r-s)]


theorem separated_summable {I : Type} (u : I → Space) (r : I → ℝ)
    (hu : ∀ i, ∑ j, (u i j)^2 = 1) (hr : ∀ i, 0 < r i) (hr' : ∀ i, r i ≤ 1)
    (sep : ∀ i j, i ≠ j → r i^2 + r j^2 ≤ chordSq (u i) (u j)) :
    Summable (fun i => r i^2) := by
  classical
  choose a ha using fun i => patch_exists (hu i)
  let B : Set Space := Set.Icc (fun _ => -2) (fun _ => 2)
  have bd (p : Fin 3 × Bool) (t : Finset I) (ht : ∀ i ∈ t, a i = p) :
      ∑ i ∈ t, (r i / 100)^2 ≤ volume.real B := by
    let A (i : I) := box p.1 (u i) (r i)
    have dis : (t : Set I).PairwiseDisjoint A := by
      intro i hi j hj hij
      exact box_disjoint (hu i) (hu j) (ht i hi ▸ ha i) (ht j hj ▸ ha j) (hr i) (hr j) (sep i j hij)
    have sub : (⋃ i ∈ t, A i) ⊆ B :=
      Set.iUnion_subset fun i => Set.iUnion_subset fun _ => box_subset _ (hr' i) (hu i)
    have h := measureReal_mono (μ := volume) sub isCompact_Icc.measure_lt_top.ne
    rw [measureReal_biUnion_finset dis (fun i _ => box_measurable _ _ _)
      (fun i _ => measure_ne_top_of_subset (box_subset _ (hr' i) (hu i)) isCompact_Icc.measure_lt_top.ne)] at h
    simpa only [A,box_measure _ _ (hr _)] using h
  have sm : Summable (fun i => (r i / 100)^2) := by
    apply summable_of_sum_le (c := ∑ _p : Fin 3 × Bool, volume.real B) (fun _ => sq_nonneg _)
    intro t
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := a) (by simp)]
    exact Finset.sum_le_sum fun p _ => bd p _ (fun i hi => (Finset.mem_filter.mp hi).2)
  convert sm.mul_left (100^2) using 1
  funext i
  ring

theorem null_of_separated {I : Type} {K : Set H} (u : I → Space) (r : I → ℝ)
    (hu : ∀ i, ∑ j, (u i j)^2 = 1) (hr : ∀ i, 0 < r i) (hr' : ∀ i, r i ≤ 1)
    (sep : ∀ i j, i ≠ j → r i^2 + r j^2 ≤ chordSq (u i) (u j))
    {C : ℝ} (hC : 0 < C)
    (cover : ∀ x ∈ ideal K, ∀ δ : ℝ, 0 < δ → ∃ i, r i < δ ∧ chordSq x (u i) < (C*r i)^2) :
    NullAtInfinity K := by
  apply null_of_caps u (fun i => C*r i) hu (fun i => mul_pos hC (hr i))
  · simpa only [mul_pow] using (separated_summable u r hu hr hr' sep).mul_left (C^2)
  · intro x hx δ hδ
    obtain ⟨i,hi,hu'⟩ := cover x hx (δ / C) (div_pos hδ hC)
    exact ⟨i,by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hi,hu'⟩

end
end CFMP7.Descent.Rigidity
