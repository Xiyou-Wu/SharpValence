import Lean_Code.Proofs.AnnulusCost

/-! R2 L1395–1468. Generalized from the numerical specialization in
CFMPA.Quant.Radial. Arbitrary number of apices and group indices. -/
noncomputable section
namespace CFMPA.Annulus
open CFMPA.Quant Finset
variable {β ι ν : Type}

theorem apex_sum (U E : Finset β) {a δ count : ℝ} (hd0 : 0 ≤ δ) (ha0 : 0 ≤ a) (b w : β → ℝ)
    (hs : E ⊆ U) (hc : (E.card : ℝ) ≤ count) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j ∈ U, b j ≤ a)
    (he : ∀ j ∈ E, w j ≤ 2*b j + 2*δ)
    (hu : ∀ j ∈ U, j ∉ E → w j = 2*b j) :
    (∑ j ∈ U, (w j)^2) ≤ 4*(∑ j ∈ U, (b j)^2) + count*((2*a+2*δ)^2-4*a^2) := by
  classical
  have ha : (∑ j ∈ E, (w j)^2) ≤ ∑ j ∈ E, (4*(b j)^2+((2*a+2*δ)^2-4*a^2)) :=
    sum_le_sum fun j hj => apex_charge (hw j) (hb j (hs hj)) hd0 (he j hj)
  have heq : (∑ j ∈ U \ E, (w j)^2) = 4*∑ j ∈ U \ E, (b j)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hu j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2]
    ring
  have hd : (E.card : ℝ)*((2*a+2*δ)^2-4*a^2) ≤ count*((2*a+2*δ)^2-4*a^2) :=
    mul_le_mul_of_nonneg_right hc (by nlinarith [mul_nonneg ha0 hd0])
  rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul] at ha
  rw [← sum_sdiff hs (f := fun j => (w j)^2), ← sum_sdiff hs (f := fun j => (b j)^2)]
  linarith only [ha,heq,hd]

theorem side_max {γ a ξ : ℝ} (hg : 0 ≤ γ) (hh : 2*(1+γ)*a ≤ ξ) (s : Finset ν) (m u : ν → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hu : ∀ i ∈ s, u i ≤ 1+γ)
    (hb : ∑ i ∈ s, m i ≤ a)
    (H : Finset β) (w : β → ℝ) (hw : ∀ j, 0 ≤ w j)
    (he : ∑ j ∈ H, w j = 2*∑ i ∈ s, m i * u i)
    {j : β} (hj : j ∈ H) : w j ≤ ξ := by
  have hc := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (hm i hi)
  rw [← sum_mul] at hc
  linarith only [single_le_sum (f := w) (fun i _ => hw i) hj,hc,mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1+γ),he,hh]

theorem radial_sum {a₁ a₂ γ δ ξ R M count : ℝ} (ha₁ : 0 ≤ a₁) (hg : 0 ≤ γ) (hd : 0 ≤ δ)
    (hξ : max (2*a₁+2*δ) (2*(1+γ)*a₂) ≤ ξ) (U E : Finset β) (H K : ι → Finset β)
    (b w : β → ℝ) (s : Finset ν) (m u v : ι → ν → ℝ) (colour : ν → ℝ)
    (hs : E ⊆ U) (hc : (E.card : ℝ) ≤ 2*count) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j ∈ U, b j ≤ a₁)
    (he : ∀ j ∈ E, w j ≤ 2*b j + 2*δ)
    (hu : ∀ j ∈ U, j ∉ E → w j = 2*b j)
    (hcover : ∀ j, j ∈ U ∨ ∃ p, j ∈ H p ∨ j ∈ K p)
    (hm : ∀ p i, i ∈ s → 0 ≤ m p i)
    (hcap : ∀ p, ∑ i ∈ s, m p i ≤ a₂)
    (hl : ∀ p i, i ∈ s → u p i ≤ 1+γ ∧ v p i ≤ 1+γ ∧
        (u p i)^2 + (v p i)^2 = 2 + 2 * γ^2 * colour i)
    (hH : ∀ p, ∑ j ∈ H p, w j = 2*∑ i ∈ s, m p i * u p i)
    (hK : ∀ p, ∑ j ∈ K p, w j = 2*∑ i ∈ s, m p i * v p i)
    (hR : ∀ P : Finset ι, (∑ j ∈ U, (b j)^2) +
      2 * (∑ p ∈ P, (∑ i ∈ s, m p i)^2) ≤ 2*R)
    (hM : ∀ P : Finset ι, 4*(∑ p ∈ P,
      (∑ i ∈ s, m p i)*(∑ i ∈ s, m p i * colour i)) ≤ M) :
    (∀ j, 0 ≤ w j ∧ w j ≤ ξ) ∧
    (∀ t : Finset β, ∑ j ∈ t, (w j)^2 ≤ 2*(4*R+γ^2*M+count*((2*a₁+2*δ)^2-4*a₁^2))) := by
  classical
  obtain ⟨hl1,hl2⟩ := max_le_iff.mp hξ
  constructor
  · intro j
    refine ⟨hw j,?_⟩
    rcases hcover j with hj|⟨p,hp|hp⟩
    · by_cases he' : j ∈ E
      · linarith only [hb j hj,he j he',hl1]
      · linarith only [hb j hj,hu j hj he',hd,hl1]
    · exact side_max hg hl2 s (m p) (u p) (hm p) (fun i hi => (hl p i hi).1)
        (hcap p) (H p) w hw (hH p) hp
    · exact side_max hg hl2 s (m p) (v p) (hm p) (fun i hi => (hl p i hi).2.1)
        (hcap p) (K p) w hw (hK p) hp
  · intro t
    obtain ⟨P,hP⟩ := finite_cover U H K hcover t
    have hu' := apex_sum U E hd ha₁ b w hs hc hw hb he hu
    have hh := sum_le_sum (s := P) fun p _ =>
      matched_charge s (m p) (u p) (v p) colour γ (hm p) (fun i hi => (hl p i hi).2.2)
        (H p) (K p) w w (fun i _ => hw i) (fun i _ => hw i) (hH p) (hK p)
    simp only [mul_assoc, sum_add_distrib, ← mul_sum] at hh
    have hf := cover_sum U H K t P hP (fun i => (w i)^2) (fun _ => sq_nonneg _)
    rw [sum_add_distrib] at hf
    linarith only [hu',hh,hf,hR P,mul_le_mul_of_nonneg_left (hM P) (sq_nonneg γ)]
end CFMPA.Annulus
