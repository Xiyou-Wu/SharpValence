import Lean_Code.Proofs.Global.Gradient

/-! R2, lemma nine, lines 2694–2698. Minimize on the length box, with the
one-sided derivative calculated even on the lower face. Coordinate tests
adapted from CFMP8.Existence.solve_lengths. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Spec CFMP7.Realization Set Real

variable {T : Type} (P : Pairing T) [Fintype T]

theorem length_box_solution (R : ℝ) (hr : 0 < R) :
    ∃ L : Edge P → ℝ, ∀ e, 0 < L e ∧ L e ≤ R ∧
      theta P L e ≤ 2*π ∧ (L e < R → theta P L e = 2*π) := by
  classical
  letI : Fintype (Edge P) := Fintype.ofSurjective _ (onto P)
  let r : Edge P → ℝ := fun _ => R
  have hn : (Icc 0 r).Nonempty := nonempty_Icc.mpr fun _ => hr.le
  obtain ⟨L,hL,hmin⟩ := isCompact_Icc.exists_isMinOn hn (energy_cont P 0).continuousOn
  have hd := (energy_deriv_within P 0 L hL.1).mono (Icc_subset_Ici_self (b := r))
  have test (e : Edge P) (t : ℝ) (ht : t ∈ Icc 0 R) :
      0 ≤ (theta P L e - 2*π) * (t - L e) := by
    let y := Function.update L e t
    have hy : y ∈ Icc 0 r := by
      constructor
      · intro j
        by_cases hji : j = e
        · subst j; simpa [y] using ht.1
        · simpa [y, hji] using hL.1 j
      · intro j
        by_cases hji : j = e
        · subst j; simpa [y,r] using ht.2
        · simpa [y, hji] using hL.2 j
    have hh := hmin.localize.hasFDerivWithinAt_nonneg hd
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 r).segment_subset hL hy))
    rw [force_apply, Finset.sum_eq_single e] at hh
    · simpa [y] using hh
    · intro j _ hji
      simp [y, hji]
    · simp
  refine ⟨L,fun e => ?_⟩
  have hpos : 0 < L e := by
    rcases (show 0 ≤ L e from hL.1 e).eq_or_lt with h|h
    · have htest := test e R ⟨hr.le,le_rfl⟩
      rw [theta_zero P L e h.symm,← h,sub_zero] at htest
      exact False.elim ((mul_neg_of_neg_of_pos (sub_neg.mpr (by positivity)) hr).not_ge htest)
    · exact h
  have hle : theta P L e ≤ 2*π := by
    by_contra! h
    exact (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr hpos)).not_ge
      (test e 0 ⟨le_rfl,hr.le⟩)
  refine ⟨hpos,hL.2 e,hle,fun htop => le_antisymm hle ?_⟩
  by_contra! hf
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr hf) (sub_pos.mpr htop)).not_ge
    (test e R ⟨hr.le,le_rfl⟩)

theorem box_solution :
    ∃ L : Edge P → ℝ, ∀ e, 0 < L e ∧ Real.cosh (L e) ≤ 2 ∧
      (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) ≤ 2*π ∧
      (Real.cosh (L e) < 2 → (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2*π) := by
  obtain ⟨L,hL⟩ := length_box_solution P (arcosh 2) (arcosh_pos (by norm_num))
  refine ⟨L,fun e => ?_⟩
  obtain ⟨hp,hu,ha,he⟩ := hL e
  have hl := arcosh_cosh hp.le
  rw [← hl, arcosh_le_arcosh (cosh_pos _) (by norm_num)] at hu
  refine ⟨hp, hu, ha, fun h => he ?_⟩
  exact hl.symm.trans_lt ((arcosh_lt_arcosh (cosh_pos _) (by norm_num)).mpr h)

end CFMPA.Global
