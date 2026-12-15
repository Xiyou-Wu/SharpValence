import Lean_Code.Proofs.Volume.Global

/-! R2, qua:main, qua:min. This is a reduction to explicit local geometric
inputs, not an unconditional theorem on hyperbolic measure. -/
noncomputable section
namespace CFMPA.Volume
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global

def Pos7 (β : Six) := ∀ i, 0 < β i ∧ β i ≤ 2*π/7

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

omit [Fintype (Edge P)] in
theorem beta_pos7 (sev : Seven P) (t : T) : Pos7 (beta P t) :=
  fun i => ⟨ell_pos P _,(beta_mem P sev t i).2⟩

theorem volume_lower {c F : Six → ℝ} {inv : Six → Six}
    (hc : ConvexOn ℝ orthant c)
    (hd : ∀ x : Six, (∀ i, 0 < x i) → HasFDerivAt c (angleForm x) x)
    (hi : ∀ β, Pos7 β → (∀ i, 0 < inv β i) ∧ angle (inv β) = β ∧
      obj c β (inv β) = vol F β)
    (sev : Seven P) {L : Edge P → ℝ} (hL : ∀ e, 0 < L e) :
    (∑ t, vol F (beta P t)) ≤ energy P c L / 2 := by
  rw [← obj_total]
  refine Finset.sum_le_sum fun t _ => ?_
  obtain ⟨hp,ha,he⟩ := hi _ (beta_pos7 P sev t)
  rw [← he]
  exact obj_min hc hd hp (fun i => (hL _).le) ha

theorem volume_regular {c F : Six → ℝ} {inv : Six → Six}
    (hc : ConvexOn ℝ orthant c)
    (hd : ∀ x : Six, (∀ i, 0 < x i) → HasFDerivAt c (angleForm x) x)
    (hi : ∀ β, Pos7 β → (∀ i, 0 < inv β i) ∧ angle (inv β) = β ∧
      obj c β (inv β) = vol F β)
    (hr : ∀ t, 0 < t → t ≤ 2*π/7 → ∀ i j, inv (diag t) i = inv (diag t) j)
    (sev : Seven P) {L : Edge P → ℝ} (hL : ∀ e, 0 < L e)
    (hsol : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2*π)
    (hdeg : ∀ e k, degree P e = degree P k) :
    energy P c L / 2 = ∑ t, vol F (beta P t) := by
  let K (e : Edge P) := inv (diag (ell P e)) 0
  have he (e : Edge P) : 0 < ell P e ∧ ell P e ≤ 2*π/7 := by
    obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
    exact beta_pos7 P sev t i
  have hk (e : Edge P) : 0 ≤ K e := (hi _ (show Pos7 (diag (ell P e)) from fun _ => he e)).1 0 |>.le
  have hK (t : T) : pull P K t = inv (beta P t) := by
    funext i
    let e := read P (t,i)
    have hβ : beta P t = diag (ell P e) := by
      funext j
      unfold beta pull diag ell
      rw [hdeg (read P (t,j)) e]
    rw [hβ]
    exact hr _ (he e).1 (he e).2 0 i
  refine le_antisymm ?_ (volume_lower P hc hd hi sev hL)
  refine (div_le_div_of_nonneg_right (energy_min P hc hd hL hsol K hk) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← obj_total]
  apply Finset.sum_le_sum
  intro t _
  rw [hK, (hi _ (beta_pos7 P sev t)).2.2]

theorem quaMain {c F : Six → ℝ} {G : I → Six → ℝ} {H : I → I → Six → ℝ} {inv : Six → Six}
    (hc : ConvexOn ℝ orthant c)
    (hd : ∀ x : Six, (∀ i, 0 < x i) → HasFDerivAt c (angleForm x) x)
    (hi : ∀ β, Pos7 β → (∀ i, 0 < inv β i) ∧ angle (inv β) = β ∧
      obj c β (inv β) = vol F β)
    (hr : ∀ t, 0 < t → t ≤ 2*π/7 → ∀ i j, inv (diag t) i = inv (diag t) j)
    (df : DAlong baseZ 2 F G) (dg : ∀ i, DAlong baseZ 2 (G i) (H i))
    (hm : GramMixed H)
    (hs : ∀ t ∈ Set.Icc baseZ 2, ∀ i j, G i (diag t) = G j (diag t))
    (conn : FaceConnected P) (sev : Seven P) {L : Edge P → ℝ} (hL : ∀ e, 0 < L e)
    (hsol : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2*π)
    {V : ℝ} (hV : energy P c L = 2*V) :
    (∑ t, D (square P t))/300 ≤ V - avgReg P F ∧
      (V - avgReg P F = (∑ t, D (square P t))/300 ↔ ∀ e k, degree P e = degree P k) := by
  have hv := volume_lower P hc hd hi sev hL
  have hs₀ := sum300 P df dg hm hs sev
  refine ⟨by linarith only [hv,hs₀.1,hV],fun he => ?_,fun hdeg => ?_⟩
  · have hh := hs₀.2 (by linarith only [hv,hs₀.1,hV,he])
    exact fun e k => ell_injective P (constant_of_local P conn (ell P) hh e k)
  · have hr₀ := volume_regular P hc hd hi hr sev hL hsol hdeg
    have hg (t : T) : vol F (beta P t) - (∑ i, regular F (beta P t i))/6 = D (square P t)/300 := by
      apply (local300 df dg hm hs (beta_mem P sev t)).2.mpr
      intro i j
      unfold beta pull ell
      rw [hdeg (read P (t,i)) (read P (t,j))]
    have htotal := Finset.sum_congr (s₁:=Finset.univ) rfl (fun t _ => hg t)
    rw [Finset.sum_sub_distrib,← avgReg_eq,← Finset.sum_div] at htotal
    linarith only [hr₀,hV,htotal]

theorem minimal_of_gap {N c : ℕ} {v V : ℝ} (hv : 0 < v) (hc : c ≤ N)
    (hV : V ≤ c*v) (h : N*v - V < v) : c = N := by
  by_contra hn
  have ht : (c:ℝ)+1 ≤ N := by exact_mod_cast (show c+1 ≤ N by omega)
  linarith only [h,hV,mul_le_mul_of_nonneg_right ht hv.le]

theorem quaMin {F : Six → ℝ} {c : ℕ} {v V : ℝ} (hv : 0 < v) (hc : c ≤ Fintype.card T)
    (hV : V ≤ c*v) (h300 : (∑ t, D (square P t))/300 ≤ V - avgReg P F)
    (h : (∑ e, (degree P e : ℝ) * (v-regular F (ell P e)))/6 -
      (∑ t, D (square P t))/300 < v) : c = Fintype.card T := by
  apply minimal_of_gap hv hc hV
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,degree_sum] at h
  unfold avgReg at h300
  linarith

end CFMPA.Volume
