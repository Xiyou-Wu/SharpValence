import Lean_Code.Proofs.AnnulusFlow

/-! R2 1260–1276 and 1395–1418. Actual throughputs on the first layer
and the two coloured outgoing legs of each perturbed apex. -/
noncomputable section
namespace CFMPA.Annulus.Flow
open CFMPA.Quant Finset Real
open scoped Classical

variable {J U I B : Type} [Fintype I] [Fintype U] [Fintype J] (F : Flow J U I B)

def level := univ.image (Function.uncurry F.loc)
def tip (q : Bool × I) := F.loc q.1 (F.apex q.1 q.2)
def peaks := univ.image F.tip

abbrev Color (I : Type) := Option (I × Bool)
def letter (s : Bool) (c : Color I) (v : B) : ℝ :=
  match c with
  | none => F.b0 s v
  | some (i,k) => F.bc s i k v

def colored : Color I → ℝ
  | none => 0
  | some _ => 1

def factor (γ : ℝ) (r : I → ℝ) (s : Bool) : Color I → ℝ
  | none => 1
  | some (i,k) => lam γ r s k i

structure Paired {ι : Type} (a₂ R M : ℝ) (W : ι → Bool → Set B) (m : ι → Color I → ℝ) : Prop where
  cover : ∀ v, v ∈ F.level ∨ ∃ p, v ∈ W p true ∨ v ∈ W p false
  other : ∀ p s v, v ∈ W p s → ∀ c, F.letter (!s) c v = 0
  matched : ∀ p s c, HasSum ((W p s).indicator (F.letter s c)) (m p c)
  cap : ∀ p, ∑ c, m p c ≤ a₂
  budget : ∀ P : Finset ι, (∑ j ∈ F.level, (F.b j)^2) + 2*(∑ p ∈ P, (∑ c, m p c)^2) ≤ 2*R
  color_budget : ∀ P : Finset ι, 4*(∑ p ∈ P,
      (∑ c, m p c)*(∑ c, m p c * colored c)) ≤ M

structure Grouped (a₁ a₂ R M : ℝ) : Prop where
  nonneg : 0 ≤ a₁
  apex : Function.Injective F.tip
  enter_zero : ∀ s u v, v ∈ F.level → F.incoming s u v = 0
  leave_zero : ∀ s u j v, v ∈ F.level → F.outgoing s u j v = 0
  cap : ∀ v ∈ F.level, F.b v ≤ a₁
  later : ∃ (ι : Type) (W : ι → Bool → Set B) (m : ι → Color I → ℝ),
    F.Paired a₂ R M W m

variable {a₁ a₂ R M γ δ ξ : ℝ} (h : Grouped F a₁ a₂ R M)
  (hg : 0 ≤ γ) (hd : F.μ * (√(1+γ^2)-1) ≤ δ) (r : I → ℝ) (hr : ∀ i, |r i| ≤ 1)

theorem letter_pos (s : Bool) (c : Color I) (v : B) : 0 ≤ F.letter s c v := by
  have hi (u) : 0 ≤ F.indicator s u v := by unfold indicator; split <;> norm_num
  have he (u) : 0 ≤ F.enter s u v := add_nonneg (F.ip _ _ _) (div_nonneg (hi _) (by norm_num))
  have hl (u j) : 0 ≤ F.leave s u j v := add_nonneg (F.op _ _ _ _) (div_nonneg (hi _) (by norm_num))
  cases c with
  | none =>
    exact add_nonneg
      (sum_nonneg fun u _ => sum_nonneg fun j _ =>
        mul_nonneg (F.pos _ _ _) (add_nonneg (he _) (hl _ _)))
      (sum_nonneg fun i _ => sum_nonneg fun _ _ => mul_nonneg F.hμ.le (he _))
  | some p => exact mul_nonneg F.hμ.le (hl _ _)

theorem coeff_sum (s : Bool) (v : B) :
    F.coeff γ r s v = 2 * ∑ c, F.letter s c v * factor γ r s c := by
  simp only [coeff,Fintype.sum_option,Fintype.sum_prod_type,letter,factor,mul_one]
  simp [mul_comm]

theorem w_pos (v : B) : 0 ≤ F.w γ r v := by
  have hh (s : Bool) : 0 ≤ F.coeff γ r s v := by
    rw [coeff_sum]
    refine mul_nonneg (by norm_num) (sum_nonneg fun c _ => mul_nonneg (F.letter_pos _ _ _) ?_)
    cases c with
    | none => exact zero_le_one
    | some p => exact sqrt_nonneg _
  exact add_nonneg (hh _) (hh _)

include h in
theorem tip_inj : Function.Injective F.tip := h.apex

theorem peaks_subset : F.peaks ⊆ F.level := by
  intro v hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨(a.1,F.apex a.1 a.2),mem_univ _,rfl⟩

theorem peaks_card : (F.peaks.card : ℝ) ≤ 2 * Fintype.card I := by
  have hh := card_image_le (f:=F.tip) (s:=univ)
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool] at hh
  unfold peaks
  exact_mod_cast hh

def extra (γ : ℝ) (r : I → ℝ) (q : Bool × I) (v : B) :=
   ∑ k, 2*(lam γ r q.1 k q.2 - 1)*F.bc q.1 q.2 k v

theorem w_eq_extra (v : B) : F.w γ r v = 2*F.b v + ∑ q, F.extra γ r q v := by
  rw [Fintype.sum_prod_type,w,coeff,coeff,b,Fintype.sum_bool,Fintype.sum_bool]
  simp only [extra,sub_mul,mul_sub,mul_one,mul_assoc,Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

include h in
theorem extra_zero {v : B} (hv : v ∈ F.level) (q : Bool × I) (hne : F.tip q ≠ v) :
    F.extra γ r q v = 0 := by
  simp [extra,bc,leave,h.leave_zero _ _ _ v hv,indicator,show F.loc q.1 (F.apex q.1 q.2) ≠ v from hne]

include h in
theorem flat_first {v : B} (hv : v ∈ F.level) (he : v ∉ F.peaks) :
    F.w γ r v = 2*F.b v := by
  rw [w_eq_extra]
  exact add_eq_left.mpr (sum_eq_zero fun q hq =>
    extra_zero F h r hv q (fun he' => he (mem_image.mpr ⟨q,hq,he'⟩)))

include h hg hd hr in
theorem apex_estimate {v : B} (he : v ∈ F.peaks) :
    F.w γ r v ≤ 2 * F.b v + 2 * δ := by
  have hv := F.peaks_subset he
  obtain ⟨⟨s,i⟩,_,eq⟩ := mem_image.mp he
  rw [w_eq_extra,sum_eq_single (s,i)]
  · have hh (k : Bool) : F.bc s i k v = F.μ/2 := by
      simp only [bc,leave,h.leave_zero _ _ _ v hv,indicator,show F.loc s (F.apex s i) = v from eq,
        ↓reduceIte]
      ring
    have hu := mul_le_mul_of_nonneg_left (weights hg (hr i)).2.2.2 F.hμ.le
    rw [extra,Fintype.sum_bool]
    simp only [hh,lam]
    cases s <;> norm_num <;> linarith only [hu,hd]
  · exact fun q _ hq => extra_zero F h r hv q (fun hq' => hq (tip_inj F h (hq'.trans eq.symm)))
  · simp

end CFMPA.Annulus.Flow
