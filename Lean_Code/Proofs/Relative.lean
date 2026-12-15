import Lean_Code.Proofs.Sequence

/-! R2 L118 and L129. Explicit relative versions of the two error estimates. -/
noncomputable section
namespace CFMPA
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Volume CFMPA.Oct CFMPA.Local
open Complexity Real

theorem relative_expansion :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (P : Pairing U) [Fintype (Edge P)] (m : ℝ),
    M ≤ m → (∀ e, m ≤ (degree P e : ℝ)) → ∀ L, Geometry P L →
      |∑ t, Q (beta P t)| ≤ C/m^2 * mass P ∧
      |physical P L - (Fintype.card U * v8 - π^2 * mass P + ∑ t, Q (beta P t))|
        ≤ C/m^4 * mass P := by
  obtain ⟨A,B,hA,hB,h⟩ := relative_deficit
  obtain ⟨D,E,hD,hE,h'⟩ := volume_asymptotic
  refine ⟨max 1 (max A D),B+E,by positivity,by positivity,?_⟩
  intro U inst P inst' m hm hd L g
  obtain ⟨hm1,hm2,hm3⟩ := (show 1 ≤ m ∧ A ≤ m ∧ D ≤ m by simpa [max_le_iff] using hm)
  have hp : 0 < m := by linarith
  have hn : 0 ≤ mass P := by unfold mass; positivity
  have he : |physical P L - (Fintype.card U * v8 - π^2 * mass P + ∑ t, Q (beta P t))|
      ≤ E/m^4 * mass P := by
    refine (h' P (fun e => hm3.trans (hd e)) L g).trans ?_
    unfold mass
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have hd' := deg_pos P e
    have hu := pow_le_pow_left₀ hp.le (hd e) 4
    field_simp
    exact hu
  constructor
  · have hb := h P m hm2 hd L g
    have hc : E/m^4 * mass P ≤ E/m^2 * mass P :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hE.le (by positivity)
        (pow_le_pow_right₀ hm1 (by decide))) hn
    rw [add_div,add_mul]
    exact abs_le.mpr (by
      obtain ⟨b₁,b₂⟩ := abs_le.mp hb
      obtain ⟨e₁,e₂⟩ := abs_le.mp (he.trans hc)
      constructor <;> linarith)
  · rw [add_div,add_mul]
    exact he.trans (le_add_of_nonneg_left (by positivity))

theorem relative_variance :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (P : Pairing U) [Fintype (Edge P)] (m : ℝ),
    M ≤ m → (∀ e, m ≤ (degree P e : ℝ)) → ∀ L, Geometry P L →
      |physical P L - average P - (∑ t, D (square P t))/64| ≤
        C/m^2 * ∑ t, D (square P t) := by
  obtain ⟨M,C,hM,hC,h⟩ := volume_variance
  refine ⟨M,C * (2*π)^2,hM,by positivity,?_⟩
  intro U inst P inst' m hm hd L g
  have hp := hM.trans_le hm
  refine (h P (fun e => hm.trans (hd e)) L g).trans ?_
  rw [mul_div_assoc,← div_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_right _ (D_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,square,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (ell_pos P (read P (t,i))).le
    (div_le_div_of_nonneg_left (by positivity) hp (hd _)) _

end CFMPA
