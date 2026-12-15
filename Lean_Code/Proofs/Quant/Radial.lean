import Lean_Code.Proofs.Quant.Limit

/-! R2 §6, lines 1395–1468. Sum the first generation, where eight
apices are perturbed, then charge every later group once. -/
namespace CFMPA.Quant
open Finset
noncomputable section

variable {β ι ν : Type}

theorem first_charge (U E : Finset β) (b w : β → ℝ)
    (hs : E ⊆ U) (hc : E.card ≤ 8) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j ∈ U, b j ≤ 0.060)
    (he : ∀ j ∈ E, w j ≤ 2*b j + 2*0.003306)
    (hu : ∀ j ∈ U, j ∉ E → w j = 2*b j) :
    (∑ j ∈ U, (w j)^2) ≤ 4*(∑ j ∈ U, (b j)^2) + 8*Δ := by
  classical
  have ha : (∑ j ∈ E, (w j)^2) ≤ ∑ j ∈ E, (4*(b j)^2+Δ) :=
    sum_le_sum fun j hj => apex_charge (hw j) (hb j (hs hj)) (by norm_num) (he j hj)
  have heq : (∑ j ∈ U \ E, (w j)^2) = 4*∑ j ∈ U \ E, (b j)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hu j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2]
    ring
  have hd : (E.card : ℝ)*Δ ≤ 8*Δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num [Δ])
  rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul] at ha
  rw [← sum_sdiff hs (f := fun j => (w j)^2), ← sum_sdiff hs (f := fun j => (b j)^2)]
  linarith only [ha,heq,hd]

/-- Every finite test set of radial vertices can be covered using finitely
many matched groups. This does not require the groups to have equal sizes. -/
theorem finite_cover (U : Finset β) (H K : ι → Finset β)
    (hc : ∀ j, j ∈ U ∨ ∃ p, j ∈ H p ∨ j ∈ K p) (t : Finset β) :
    ∃ P : Finset ι, ∀ j ∈ t, j ∈ U ∨ ∃ p ∈ P, j ∈ H p ∨ j ∈ K p := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert j t _ ih =>
    obtain ⟨P,hP⟩ := ih
    rcases hc j with hj|⟨p,hp⟩
    · refine ⟨P,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|ht
      · exact .inl hj
      · exact hP i ht
    · refine ⟨insert p P,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|ht
      · exact .inr ⟨p,mem_insert_self _ _,hp⟩
      rcases hP i ht with hu|⟨p',hp',he⟩
      · exact .inl hu
      · exact .inr ⟨p',mem_insert_of_mem hp',he⟩

theorem cover_sum (U : Finset β) (H K : ι → Finset β)
    (t : Finset β) (P : Finset ι)
    (hc : ∀ j ∈ t, j ∈ U ∨ ∃ p ∈ P, j ∈ H p ∨ j ∈ K p)
    (f : β → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ j ∈ t, f j) ≤ (∑ j ∈ U, f j) +
      (∑ p ∈ P, ((∑ j ∈ H p, f j)+(∑ j ∈ K p, f j))) := by
  classical
  have sub (s r : Finset β) : (∑ j ∈ s ∪ r, f j) ≤ (∑ j ∈ s, f j) + ∑ j ∈ r, f j := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => hf j)
  let g (p) := H p ∪ K p
  have hsub : t ⊆ U ∪ P.biUnion g := by
    intro j hj
    rcases hc j hj with hu|⟨p,hp,hj'⟩
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_union.mpr hj'⟩)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j))
  apply le_trans (sub U _)
  apply add_le_add le_rfl
  clear hsub hc
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [biUnion_insert,sum_insert hp]
    exact (sub _ _).trans (add_le_add (sub _ _) ih)

theorem side_cap (s : Finset ν) (m u : ν → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hu : ∀ i ∈ s, u i ≤ 1.5)
    (hb : ∑ i ∈ s, m i ≤ 0.46*0.060)
    (H : Finset β) (w : β → ℝ) (hw : ∀ j, 0 ≤ w j)
    (he : ∑ j ∈ H, w j = 2*∑ i ∈ s, m i * u i)
    {j : β} (hj : j ∈ H) : w j ≤ 0.13 := by
  have hc := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (hm i hi)
  rw [← sum_mul] at hc
  linarith only [single_le_sum (f := w) (fun i _ => hw i) hj,hc,hb,he]

/-- m p is the common vector of colour totals, including uncoloured mass.
The two inequalities on R_* have been added to give hR. -/
theorem radial_estimate (U E : Finset β) (H K : ι → Finset β)
    (b w : β → ℝ) (s : Finset ν) (m u v : ι → ν → ℝ) (colour : ν → ℝ)
    (hs : E ⊆ U) (hc : E.card ≤ 8) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j ∈ U, b j ≤ 0.060)
    (he : ∀ j ∈ E, w j ≤ 2*b j + 2*0.003306)
    (hu : ∀ j ∈ U, j ∉ E → w j = 2*b j)
    (hcover : ∀ j, j ∈ U ∨ ∃ p, j ∈ H p ∨ j ∈ K p)
    (hm : ∀ p i, i ∈ s → 0 ≤ m p i)
    (hcap : ∀ p, ∑ i ∈ s, m p i ≤ 0.46*0.060)
    (hl : ∀ p i, i ∈ s → u p i ≤ 1.5 ∧ v p i ≤ 1.5 ∧
        (u p i)^2 + (v p i)^2 = 2 + 2 * (1/2)^2 * colour i)
    (hH : ∀ p, ∑ j ∈ H p, w j = 2*∑ i ∈ s, m p i * u p i)
    (hK : ∀ p, ∑ j ∈ K p, w j = 2*∑ i ∈ s, m p i * v p i)
    (hR : ∀ P : Finset ι, (∑ j ∈ U, (b j)^2) +
      2 * (∑ p ∈ P, (∑ i ∈ s, m p i)^2) ≤ 2*Rstar)
    (hM : ∀ P : Finset ι, 4*(∑ p ∈ P,
      (∑ i ∈ s, m p i)*(∑ i ∈ s, m p i * colour i)) ≤ Mstar) :
    (∀ j, 0 ≤ w j ∧ w j ≤ 0.13) ∧
    (∀ t : Finset β, ∑ j ∈ t, (w j)^2 ≤ radialBudget) := by
  classical
  constructor
  · intro j
    refine ⟨hw j,?_⟩
    rcases hcover j with hj|⟨p,hp|hp⟩
    · by_cases he' : j ∈ E
      · linarith only [hb j hj,he j he']
      · linarith only [hb j hj,hu j hj he']
    · exact side_cap s (m p) (u p) (hm p) (fun i hi => (hl p i hi).1)
        (hcap p) (H p) w hw (hH p) hp
    · exact side_cap s (m p) (v p) (hm p) (fun i hi => (hl p i hi).2.1)
        (hcap p) (K p) w hw (hK p) hp
  · intro t
    obtain ⟨P,hP⟩ := finite_cover U H K hcover t
    have hu' := first_charge U E b w hs hc hw hb he hu
    have hh := sum_le_sum (s := P) fun p _ =>
      matched_charge s (m p) (u p) (v p) colour (1/2) (hm p) (fun i hi => (hl p i hi).2.2)
        (H p) (K p) w w (fun i _ => hw i) (fun i _ => hw i) (hH p) (hK p)
    simp only [mul_assoc, sum_add_distrib, ← mul_sum] at hh
    have hf := cover_sum U H K t P hP (fun i => (w i)^2) (fun _ => sq_nonneg _)
    rw [sum_add_distrib] at hf
    unfold radialBudget
    linarith only [hu',hh,hf,hR P,hM P]

end
end CFMPA.Quant
