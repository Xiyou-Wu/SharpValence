import Lean_Code.Proofs.Volume.Grouping

/-! R2 1419–1468. Colours on opposite sides have equal total mass.
Rather than asserting finiteness of a group, restrict it to any
finite test set and keep an upper bound by the whole colour total. -/
noncomputable section
namespace CFMPA.Annulus.Flow
open CFMPA.Quant Finset Real
open scoped Classical

variable {J U I B ι : Type} [Fintype I] [Fintype U] [Fintype J] {F : Flow J U I B}
  {a₂ R M γ ξ : ℝ} {W : ι → Bool → Set B} {m : ι → Color I → ℝ}
  (h : Paired F a₂ R M W m) (hg : 0 ≤ γ) (r : I → ℝ) (hr : ∀ i, |r i| ≤ 1)

section
omit [Fintype I]
theorem factor_nonneg (s : Bool) (c : Color I) : 0 ≤ factor γ r s c := by
  cases c with
  | none => exact zero_le_one
  | some p => exact sqrt_nonneg _

include hg hr in
theorem factor_cap (s : Bool) (c : Color I) : factor γ r s c ≤ 1+γ := by
  rcases c with _|⟨i,k⟩
  · exact le_add_of_nonneg_right hg
  simp only [factor,lam]
  split
  · exact (weights hg (hr i)).2.1
  · exact (weights hg (hr i)).2.2.1

include hg hr in
theorem factor_twice (c : Color I) :
    factor γ r true c ^ 2 + factor γ r false c ^ 2 = 2+2*γ^2*colored c := by
  rcases c with _|⟨i,k⟩
  · norm_num [factor,colored]
  have hw := (weights hg (hr i)).1
  cases k <;> norm_num [factor,colored,lam] <;> linarith only [hw]

end
include h

theorem Paired.nonneg (p : ι) (c : Color I) : 0 ≤ m p c := by
  refine (h.matched p true c).nonneg fun v => ?_
  exact Set.indicator_nonneg (fun _ _ => F.letter_pos _ _ _) _

theorem Paired.group_eq (p : ι) (s : Bool) (v : B) (hv : v ∈ W p s) :
    F.w γ r v = 2 * ∑ c, F.letter s c v * factor γ r s c := by
  have he := h.other p s v hv
  cases s <;> simp only [w,coeff_sum] <;> simp at he <;> simp [he]

theorem Paired.group_le (p : ι) (s : Bool) (H : Finset B)
    (hu : ∀ v ∈ H, v ∈ W p s) :
    ∑ v ∈ H, F.w γ r v ≤ 2 * ∑ c, m p c * factor γ r s c := by
  rw [sum_congr rfl (fun v hv => h.group_eq (γ:=γ) r p s v (hu v hv)),← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun c _ => ?_
  have hm := h.matched p s c
  have Hm : ∑ v ∈ H, F.letter s c v ≤ m p c := by
    refine le_trans (b:=∑ v ∈ H, (W p s).indicator (F.letter s c) v) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun v hv => (Set.indicator_of_mem (hu v hv) _).symm)
    exact (hm.summable.sum_le_tsum H (fun v _ =>
      Set.indicator_nonneg (fun _ _ => F.letter_pos _ _ _) v)).trans hm.tsum_eq.le
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right Hm (factor_nonneg _ _ _)

include hg hr in
theorem Paired.cap_one (hξ : 2*(1+γ)*a₂ ≤ ξ) (p : ι) (s : Bool) (v : B)
    (hv : v ∈ W p s) : F.w γ r v ≤ ξ := by
  have h1 := h.group_le (γ:=γ) r p s {v} (by simpa using hv)
  rw [sum_singleton] at h1
  have h2 := sum_le_sum (s:=univ) fun c _ =>
      mul_le_mul_of_nonneg_left (factor_cap hg r hr s c) (h.nonneg p c)
  rw [← sum_mul] at h2
  linarith only [h1,h2,hξ,mul_le_mul_of_nonneg_left (h.cap p) (by positivity : 0 ≤ 1+γ)]

include hg hr in
theorem Paired.charge_pair (p : ι) (H K : Finset B)
    (hu : ∀ v ∈ H, v ∈ W p true) (hv : ∀ v ∈ K, v ∈ W p false) :
    (∑ j ∈ H, (F.w γ r j)^2) + (∑ j ∈ K, (F.w γ r j)^2) ≤
      8 * (∑ c, m p c)^2 + 8 * γ^2 * (∑ c, m p c) * ∑ c, m p c * colored c := by
  have aux (s : Bool) (D : Finset B) (hD : ∀ v ∈ D, v ∈ W p s) :
      ∑ j ∈ D, (F.w γ r j)^2 ≤ (2 * ∑ c, m p c * factor γ r s c)^2 :=
    (sum_sq_le_sq_sum_of_nonneg (fun i _ => F.w_pos r i)).trans
      (pow_le_pow_left₀ (sum_nonneg (fun i _ => F.w_pos r i))
        (h.group_le r p s D hD) _)
  apply (add_le_add (aux true H hu) (aux false K hv)).trans
  have he : (∑ i, m p i * (factor γ r true i)^2) +
      (∑ i, m p i * (factor γ r false i)^2) =
      2 * (∑ i, m p i) + 2 * γ^2 * (∑ i, m p i * colored i) := by
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_add,factor_twice hg r hr]
    ring
  linarith only [weighted_sq univ (m p) (factor γ r true) (fun c _ => h.nonneg p c),
    weighted_sq univ (m p) (factor γ r false) (fun c _ => h.nonneg p c),
    congrArg (fun t => (∑ i, m p i)*t) he]

end CFMPA.Annulus.Flow
