import Lean_Code.Proofs.Sharp.Strict
import Lean_Code.Proofs.Quant.Lower

/-! R2 L171 and L181–185. -/
noncomputable section
namespace CFMPA
open CFMP7 CFMP7.Realization CFMP7.Spec Real
open scoped Classical

theorem uniform_strict {T : Type} [Fintype T] (P : Pairing T) (d : Seven P) :
    Sharp.Strict P (Sharp.uniform P) ∧
    ∀ x, ∑ s ∈ Sharp.star x, Sharp.uniform P s ≤ 6*π/7 := by
  have H (x) : ∑ s ∈ Sharp.star x, Sharp.uniform P s ≤ 6*π/7 := by
    calc
      _ ≤ ∑ _s ∈ Sharp.star x, 2*π/7 := by
        apply Finset.sum_le_sum
        intro s _
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        exact_mod_cast d (read P s)
      _ = _ := by rw [Finset.sum_const,Sharp.star_card,nsmul_eq_mul];norm_num;ring
  refine ⟨⟨fun s => div_pos (by positivity) (by exact_mod_cast degree_pos P (read P s)),?_,
    fun x => (H x).trans_lt (by linarith [pi_pos])⟩,H⟩
  intro e
  have hcard : (0 : ℝ) < (slots P e).card := by exact_mod_cast degree_pos P e
  calc
    _ = ∑ _s ∈ slots P e, 2 * π / (slots P e).card := by
      exact Finset.sum_congr rfl fun s hs => by
        unfold Sharp.uniform
        rw [(Finset.mem_filter.mp hs).2]
        rfl
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (ne_of_gt hcard)]

theorem valence_ten :
    9*arccos (4/5) < 2*π ∧ 2*π < 10*arccos (4/5) := by
  set b := arccos (4/5)
  have he : cos b = 4/5 := cos_arccos (by norm_num) (by norm_num)
  have hp : 0 ≤ b := arccos_nonneg _
  have hu : b ≤ π := arccos_le_pi _
  have hi : b < π/3 := by
    by_contra! h
    have H := cos_le_cos_of_nonneg_of_le_pi (by positivity) hu h
    rw [he,cos_pi_div_three] at H
    norm_num at H
  have hl : π/5 < b := by
    by_contra! h
    have H := cos_le_cos_of_nonneg_of_le_pi hp (by linarith [pi_pos]) h
    rw [cos_pi_div_five,he] at H
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5),sqrt_nonneg (5:ℝ)]
  have ht : 3*b < 2*π/3 := by
    by_contra! h
    have H := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h
    rw [cos_three_mul,he,show 2*π/3=π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at H
    norm_num at H
  constructor <;> linarith

end CFMPA
