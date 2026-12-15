import Lean_Code.Proofs.Volume.GroupCharge

/-! R2 1406–1468. First layer plus arbitrary (possibly infinite)
matched groups on the remaining radial disks. -/
noncomputable section
namespace CFMPA.Annulus.Flow
open CFMPA.Quant Finset Real
open scoped Classical

variable {J U I B : Type} [Fintype I] [Fintype U] [Fintype J]

private theorem choose_groups {ι : Type} (A : Finset B) (W : ι → Bool → Set B)
    (hc : ∀ j, j ∈ A ∨ ∃ p, j ∈ W p true ∨ j ∈ W p false) (t : Finset B) :
    ∃ P : Finset ι, ∀ j ∈ t, j ∈ A ∨ ∃ p ∈ P, j ∈ W p true ∨ j ∈ W p false := by
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert j t _ ih =>
    obtain ⟨P,hP⟩ := ih
    rcases hc j with hj|⟨p,hp⟩
    · refine ⟨P,fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl|ht
      · exact .inl hj
      exact hP i ht
    · refine ⟨insert p P,fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl|ht
      · exact .inr ⟨p,mem_insert_self _ _,hp⟩
      rcases hP i ht with hu|⟨p',hp',he⟩
      · exact .inl hu
      exact .inr ⟨p',mem_insert_of_mem hp',he⟩

theorem grouped_sum (F : Flow J U I B) {a₁ a₂ R M γ δ ξ : ℝ} (h : Grouped F a₁ a₂ R M)
    (hg : 0 ≤ γ) (hd : F.μ * (√(1+γ^2)-1) ≤ δ)
    (hξ : max (2*a₁+2*δ) (2*(1+γ)*a₂) ≤ ξ) (r : I → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    (∀ v, 0 ≤ F.w γ r v ∧ F.w γ r v ≤ ξ) ∧
    (∀ t : Finset B, ∑ v ∈ t, F.w γ r v ^ 2 ≤
      2*(4*R+γ^2*M+(Fintype.card I:ℝ)*((2*a₁+2*δ)^2-4*a₁^2))) := by
  have hh : 1 ≤ √(1+γ^2) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have hd0 := (mul_nonneg F.hμ.le (sub_nonneg.mpr hh)).trans hd
  obtain ⟨hl1,hl2⟩ := max_le_iff.mp hξ
  obtain ⟨ι,W,m,H⟩ := h.later
  constructor
  · intro j
    refine ⟨F.w_pos r j,?_⟩
    rcases H.cover j with hj|⟨p,hp|hp⟩
    · by_cases he : j ∈ F.peaks
      · linarith only [h.cap j hj,apex_estimate F h hg hd r hr he,hl1]
      · linarith only [h.cap j hj,flat_first F h (γ:=γ) r hj he,hd0,hl1]
    · exact H.cap_one hg r hr hl2 p true j hp
    · exact H.cap_one hg r hr hl2 p false j hp
  · intro t
    obtain ⟨P,hP⟩ := choose_groups F.level W H.cover t
    let A (p : ι) := t.filter (fun v => v ∈ W p true)
    let D (p : ι) := t.filter (fun v => v ∈ W p false)
    have hp : ∀ j ∈ t, j ∈ F.level ∨ ∃ p ∈ P, j ∈ A p ∨ j ∈ D p := by
      intro j hj
      rcases hP j hj with h|⟨p,hp,h⟩
      · exact .inl h
      · exact .inr ⟨p,hp,by simpa [A,D,hj] using h⟩
    have hu := apex_sum F.level F.peaks hd0 h.nonneg F.b (F.w γ r)
      F.peaks_subset F.peaks_card (F.w_pos r) h.cap
      (fun _ hj => apex_estimate F h hg hd r hr hj) (fun _ hj he => flat_first F h r hj he)
    have hq := sum_le_sum (s:=P) fun p _ =>
      H.charge_pair hg r hr p (A p) (D p) (fun _ hv => (mem_filter.mp hv).2)
        (fun _ hv => (mem_filter.mp hv).2)
    simp only [mul_assoc,sum_add_distrib,← mul_sum] at hq
    have hf := cover_sum F.level A D t P hp (fun v => F.w γ r v ^ 2) (fun _ => sq_nonneg _)
    rw [sum_add_distrib] at hf
    linarith only [hu,hq,hf,H.budget P,mul_le_mul_of_nonneg_left (H.color_budget P) (sq_nonneg γ)]

end CFMPA.Annulus.Flow
