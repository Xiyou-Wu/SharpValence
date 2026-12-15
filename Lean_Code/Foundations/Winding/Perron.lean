import Lean_Code.Foundations.Shared.Ball

/-! R2. Simultaneous solution with clipped radii by Perron's method. At
a minimum of the total radius, every free coordinate is tight. -/
namespace CFMP7.Winding
open Filter Set
open scoped Topology Classical
noncomputable section

theorem perron_box {V : Type} [Fintype V] {l u : V → ℝ} (h : l ≤ u)
    (A : V → (V → ℝ) → ℝ) (t : ℝ)
    (hc : ∀ i r, r ∈ Icc l u → ContinuousAt (A i) r)
    (hm : ∀ i r s, r ∈ Icc l u → s ∈ Icc l u → r ≤ s → r i = s i → A i r ≤ A i s) :
    ∃ r ∈ Icc l u, ∀ i, (r i < u i → A i r ≤ t) ∧ (l i < r i → t ≤ A i r) := by
  let S := {r ∈ Icc l u | ∀ i, A i r ≤ t ∨ r i = u i}
  have hs : IsClosed S := by
    have eq : S = Icc l u ∩ ⋂ i, ({r ∈ Icc l u | A i r ≤ t} ∪ {r | r i = u i}) := by
      ext r
      simp only [S,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_union]
      grind
    rw [eq]
    apply isClosed_Icc.inter
    apply isClosed_iInter
    intro i
    exact (isClosed_Icc.isClosed_le
      (fun r hr => (hc i r hr).continuousWithinAt) continuousOn_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset hs (fun _ hr => hr.1)
  have hu : u ∈ S := ⟨⟨h,le_rfl⟩,fun _ => Or.inr rfl⟩
  obtain ⟨r,hr,hmin⟩ := hk.exists_isMinOn ⟨u,hu⟩
    (f := fun s => ∑ i, s i) (by fun_prop)
  refine ⟨r,hr.1,fun i => ⟨fun hi => (hr.2 i).resolve_right hi.ne,?_⟩⟩
  intro hi
  by_contra! hh
  let g (x : ℝ) (j : V) := if j = i then x else r j
  have hg : Continuous g := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · simp [g,hj,continuous_id']
    · simp [g,hj,continuous_const]
  have eg : g (r i) = r := by
    ext j
    simp [g]
    exact fun e => congrArg r e.symm
  have hc' : ContinuousAt (A i ∘ g) (r i) :=
    ContinuousAt.comp (by rw [eg]; exact hc i r hr.1) hg.continuousAt
  have ev : ∀ᶠ x in 𝓝[<] (r i), l i < x ∧ x < r i ∧ A i (g x) < t := by
    have evt : ∀ᶠ x in 𝓝 (r i), A i (g x) < t :=
      hc'.eventually (gt_mem_nhds (by simpa [eg] using hh : (A i ∘ g) (r i) < t))
    filter_upwards [Ioo_mem_nhdsLT hi,evt.filter_mono nhdsWithin_le_nhds] with x hx hx'
    exact ⟨hx.1,hx.2,hx'⟩
  obtain ⟨x,hxl,hxr,hxt⟩ := ev.exists
  have hl : l ≤ g x := by
    intro j
    by_cases hj : j = i
    · simpa [g,hj] using hxl.le
    · simpa [g,hj] using hr.1.1 j
  have hle : g x ≤ r := by
    intro j
    by_cases hj : j = i
    · simpa [g,hj] using hxr.le
    · simp [g,hj]
  have hbox : g x ∈ Icc l u := ⟨hl,hle.trans hr.1.2⟩
  have hx : g x ∈ S := by
    refine ⟨hbox,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact Or.inl hxt.le
    have he : g x j = r j := if_neg hj
    exact (hr.2 j).imp ((hm j _ _ hbox hr.1 hle he).trans) (he.trans)
  have hlt : ∑ j, g x j < ∑ j, r j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ _,by simpa [g] using hxr⟩
  exact hlt.not_ge (hmin hx)

end
end CFMP7.Winding

namespace CFMP7.Winding.Radii
open scoped Classical
noncomputable section

/-- A radius near zero forces an entire cluster to split off at a scale
gap, even when several radii are equal. -/
theorem cluster {V : Type} [Fintype V] {r : V → ℝ} {e : ℝ} (he : 0 < e) (he' : e < 1)
    {x : V} (hx : r x ≤ e^(Fintype.card V+2)) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ i ∈ S, r i < 1) ∧
      ∀ i ∈ S, ∀ j ∉ S, r i ≤ e*r j := by
  let s (k : ℕ) := Finset.univ.filter (fun i => r i ≤ e^(k+1))
  have sub (k : ℕ) : s (k+1) ⊆ s k := by
    intro i hi
    simp [s] at hi ⊢
    exact hi.trans (pow_le_pow_of_le_one he.le he'.le (by omega))
  obtain ⟨k,hk,h⟩ : ∃ k ≤ Fintype.card V, s (k+1) = s k := by
    by_contra! h
    have hc (k : ℕ) (hk : k ≤ Fintype.card V+1) :
        (s k).card + k ≤ Fintype.card V := by
      induction k with
      | zero => simpa using Finset.card_le_univ (s 0)
      | succ k ih =>
        have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨sub k,h k (by omega)⟩)
        specialize ih (by omega)
        omega
    specialize hc (Fintype.card V+1) le_rfl
    omega
  refine ⟨s k,⟨x,?_⟩,?_,?_⟩
  · simp [s]
    exact hx.trans (pow_le_pow_of_le_one he.le he'.le (by omega))
  · intro i hi
    simp [s] at hi
    exact hi.trans_lt (pow_lt_one₀ he.le he' (by omega))
  intro i hi j hj
  rw [← h] at hi
  simp [s] at hi hj
  rw [pow_succ'] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hj.le he.le)

end
end CFMP7.Winding.Radii
