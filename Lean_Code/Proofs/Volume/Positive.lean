import Lean_Code.Proofs.Volume.Legendre
import Lean_Code.Proofs.Hessian.Gradient

/-! R2 §10 on the positive angle cube. No differentiability at zero
angles is needed here, since each finite tuple has maximum z less than 2. -/
noncomputable section
namespace CFMPA.Volume
open Real Set CFMPA.Global CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Local

theorem z_lt {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2*π/7) : z t < 2 := by
  have hc : cos t < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (show t ≤ π by linarith [pi_pos]) ht
  have hp := z_box (show t ∈ range7 from ⟨ht.le,ht'⟩)
  exact lt_of_le_of_ne hp.2 (fun h => by
    have e := cOf_z (show t ∈ range7 from ⟨ht.le,ht'⟩)
    rw [h] at e
    norm_num [cOf] at e
    linarith)

theorem extremalAt {H : I → I → Six → ℝ} {b : ℝ} (hb : b < 2) (h : GramMixedAt b H)
    (x : Six) (hx : x ∈ Box baseZ b) (i j : I) (he : Extreme x i j) :
    weights i j ≤ H i j x := by
  obtain ⟨r,_,rj,hr⟩ := h x hx i j he
  have hi (l : I) := cOf_bounds (show x (r l) ∈ Icc baseZ 2 from
    ⟨(hx _).1,(hx _).2.trans hb.le⟩)
  have hl (l : I) : cOf (x (r 0)) ≤ cOf (x (r l)) := by
    rw [rj]
    exact cOf_mono (hx j).1 (he.2.2 _)
  unfold weights
  dsimp only at hr
  split_ifs at hr ⊢
  · rw [hr.2]
    exact mixed_opposite (hi 0).1 (hl 5) (hl 1) (hl 2) (hl 3) (hl 4) (hi 5).2 (hi 1).2 (hi 2).2
  · rw [hr.2]
    exact mixed_adjacent (hi 0).1 (hl 1) (hl 2) (hl 3) (hl 4) (hl 5)
      (hi 1).2 (hi 2).2 (hi 3).2 (hi 4).2 (hi 5).2

theorem localPositive (v : ℝ) {H : I → I → Six → ℝ}
    (dg : ∀ b : ℝ, b < 2 → ∀ i, DAlong baseZ b (G i) (H i))
    (hm : ∀ b : ℝ, b < 2 → GramMixedAt b H)
    {β : Six} (hp : Pos7 β) :
    let gap := vol (F v) β - (∑ i, regular (F v) (β i))/6
    D (fun i => β i ^ 2) / 300 ≤ gap ∧
      (gap = D (fun i => β i ^ 2) / 300 ↔ ∀ i j, β i = β j) := by
  have hβ (i) : β i ∈ range7 := ⟨(hp i).1.le,(hp i).2⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset I) (z ∘ β) Finset.univ_nonempty
  have hb := z_lt (hp j).1 (hp j).2
  have h := clip_model weights weights_symm (D_F v hb) (dg _ hb) (extremalAt hb (hm _ hb))
    (fun t _ i j => G_diag t i j)
    (x := z ∘ β) (fun i => ⟨(z_box (hβ i)).1,hj i (Finset.mem_univ _)⟩)
  rw [weights_model] at h
  have hc : (21/100 * Ua (z ∘ β) - 44/125 * Uo (z ∘ β))/4 ≤
      vol (F v) β - (∑ i, regular (F v) (β i))/6 := by
    change _ ≤ -F v (z ∘ β)/2 - (∑ i, -F v (diag ((z ∘ β) i))/2)/6
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
    linarith only [h]
  obtain ⟨hl,he⟩ := compare300 hc (z_pair_bounds hβ).1 (z_pair_bounds hβ).2
  refine ⟨hl, fun eq i j => ?_, fun hconst => ?_⟩
  · have p := he eq i j
    nlinarith only [p,(hβ i).1,(hβ j).1]
  · have hd := (D_zero_iff (fun i => β i ^ 2)).mpr (fun i j => congrArg (·^2) (hconst i j))
    have heq : β = diag (β 0) := funext (fun i => hconst i 0)
    rw [hd,heq]
    simp [diag,regular,vol]

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

theorem positive300 (v : ℝ) {H : I → I → Six → ℝ}
    (dg : ∀ b : ℝ, b < 2 → ∀ i, DAlong baseZ b (G i) (H i))
    (hm : ∀ b : ℝ, b < 2 → GramMixedAt b H)
    (conn : FaceConnected P) (sev : Seven P) {L : Edge P → ℝ} (hL : ∀ e, 0 < L e)
    (hsol : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2*π) :
    let V := energy P (cov (2*v)) L / 2
    (∑ t, D (square P t))/300 ≤ V - avgReg P (F v) ∧
      (V - avgReg P (F v) = (∑ t, D (square P t))/300 ↔ ∀ e k, degree P e = degree P k) := by
  let f (t : T) := vol (F v) (beta P t) - (∑ i, regular (F v) (beta P t i))/6 - D (square P t)/300
  have h (t : T) := localPositive v dg hm (beta_pos7 P sev t)
  have hn (t : T) (_ : t ∈ Finset.univ) : 0 ≤ f t := sub_nonneg.mpr (h t).1
  have he : (∑ t, f t) = (∑ t, vol (F v) (beta P t)) - avgReg P (F v) -
      (∑ t, D (square P t))/300 := by
    simp only [f,Finset.sum_sub_distrib,Finset.sum_div,avgReg_eq]
  have hv := volume_lower P (cov_convex _) (cov_deriv _) (legendre_value v) sev hL
  have hh := Finset.sum_nonneg hn
  dsimp only
  refine ⟨by linarith only [hv,he,hh],fun eq => ?_,fun hdeg => ?_⟩
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (by linarith only [hv,he,hh,eq])
    have hc (t : T) := (h t).2.mp (sub_eq_zero.mp (hz t (Finset.mem_univ _)))
    exact fun e k => ell_injective P (constant_of_local P conn (ell P) hc e k)
  · have hreg := volume_regular P (cov_convex _) (cov_deriv _) (legendre_value v)
      (fun t _ _ => inv_diag t) sev hL hsol hdeg
    have hz : (∑ t, f t) = 0 := by
      refine Finset.sum_eq_zero fun t _ => sub_eq_zero.mpr ((h t).2.mpr ?_)
      intro i j
      unfold beta pull ell
      rw [hdeg (read P (t,i)) (read P (t,j))]
    linarith only [he,hreg,hz]

theorem qua_energy (v : ℝ) (conn : FaceConnected P) (sev : Seven P)
    {L : Edge P → ℝ} (hL : ∀ e, 0 < L e)
    (hsol : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2*π) :
    let V := energy P (cov (2*v)) L / 2
    (∑ t, D (square P t))/300 ≤ V - avgReg P (F v) ∧
      (V - avgReg P (F v) = (∑ t, D (square P t))/300 ↔ ∀ e k, degree P e = degree P k) :=
  positive300 P v (H:=Hessian.mixed) (fun _ hb => Hessian.DAlong_G hb)
    (fun _ hb => Hessian.gram_mixed hb) conn sev hL hsol

end CFMPA.Volume
