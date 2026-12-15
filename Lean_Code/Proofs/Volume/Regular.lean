import Lean_Code.Proofs.Volume.Transfer

/-! R2 §9, vol:min. The upper and lower bounds do not require face connectivity. -/
noncomputable section
namespace CFMPA.Volume
open Real Set Filter Topology CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Local CFMPA.Global

def rLen (t : ℝ) := Hessian.invLength (diag t) 0

theorem rLen_properties (v t : ℝ) (hp : 0 < t) (ht : t ≤ 2*π/7) :
    0 < rLen t ∧ angle (diag (rLen t)) = diag t ∧
      obj (cov (2*v)) (diag t) (diag (rLen t)) = regular (F v) t := by
  obtain ⟨hl,ha,ho⟩ := legendre_value v (diag t) (fun _ => ⟨hp,ht⟩)
  have he : diag (rLen t) = Hessian.invLength (diag t) := funext (fun i => inv_diag t 0 i)
  rw [he]
  exact ⟨hl 0,ha,ho⟩

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

def meanAngle := 2*π * Fintype.card (Edge P) / (6 * Fintype.card T)

theorem weighted_total : (∑ e, (degree P e : ℝ) * ell P e) = 2*π * Fintype.card (Edge P) := by
  have he (e) : (degree P e : ℝ) * ell P e = 2*π := mul_div_cancel₀ _ (deg_pos P e).ne'
  simp [he,mul_comm]

theorem mean_bounds [Nonempty T] (sev : Seven P) :
    0 < meanAngle P ∧ meanAngle P ≤ 2*π/7 := by
  have hT : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty (Edge P) := ⟨read P (Classical.arbitrary T,0)⟩
  have hE : 0 < (Fintype.card (Edge P) : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · unfold meanAngle; positivity
  have h : (∑ _e : Edge P, (7:ℝ)) ≤ ∑ e, (degree P e : ℝ) :=
    Finset.sum_le_sum (fun e _ => by exact_mod_cast sev e)
  rw [degree_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [meanAngle,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]

theorem trial_regular (v t : ℝ) (hp : 0 < t) (ht : t ≤ 2*π/7) :
    energy P (cov (2*v)) (fun _ => rLen t) / 2 =
      Fintype.card T * regular (F v) t +
      rLen t * (6*Fintype.card T*t-2*π*Fintype.card (Edge P))/2 := by
  have he := (rLen_properties v t hp ht).2.2
  rw [← he]
  unfold energy obj
  have h (u : T) : pull P (fun _ => rLen t) u = diag (rLen t) := rfl
  simp only [h,show (∑ i, diag (rLen t) i * diag t i) = 6 * (rLen t * t) by simp [diag],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem constant_critical (v t : ℝ) (hp : 0 < t) (ht : t ≤ 2*π/7)
    (hm : IsMinOn (energy P (cov (2*v))) (Ici 0) (fun _ => rLen t)) :
    ∀ e, ell P e = t := by
  classical
  let K : Edge P → ℝ := fun _ => rLen t
  obtain ⟨hr,ha,_⟩ := rLen_properties v t hp ht
  have ho : IsOpen {z : Edge P → ℝ | ∀ i, 0 < z i} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hmin : IsLocalMin (energy P (cov (2*v))) K :=
    hm.isLocalMin (mem_of_superset (ho.mem_nhds (show K ∈ _ from fun _ => hr))
      (fun _ h i => (h i).le))
  have hz := hmin.hasFDerivAt_eq_zero (energy_deriv P _ K (fun _ => hr))
  intro e
  have hh := congrArg (fun f : (Edge P → ℝ) →L[ℝ] ℝ => f (Pi.single e 1)) hz
  have he : theta P K e = 2*π := by
    simpa [force_apply,Pi.single_apply,sub_eq_zero] using hh
  have hang (s : SlotAt T) : dihedral P (Real.cosh ∘ K) s = t :=
    congrFun ha s.2
  simp only [theta,hang,Finset.sum_const,nsmul_eq_mul] at he
  rw [ell,div_eq_iff (deg_pos P e).ne',mul_comm t]
  exact he.symm

theorem upper_regular [Nonempty T] (v : ℝ) (sev : Seven P) {L : Edge P → ℝ}
    (hL : Equations P L) :
    let V := energy P (cov (2*v)) L / 2
    let B := Fintype.card T * regular (F v) (meanAngle P)
    V ≤ B ∧ (V = B → ∀ e k, degree P e = degree P k) := by
  have hp := mean_bounds P sev
  have hT : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have he := trial_regular P v _ hp.1 hp.2
  rw [show 6*(Fintype.card T : ℝ)*meanAngle P = 2*π*Fintype.card (Edge P) from
    mul_div_cancel₀ _ (by positivity),sub_self,mul_zero,zero_div,add_zero] at he
  have hr := (rLen_properties v _ hp.1 hp.2).1
  have hmin := energy_minimum P (2*v) L hL.1 hL.2
  have htrial := hmin (show (fun _ : Edge P => rLen (meanAngle P)) ∈ Ici (0 : Edge P → ℝ)
    from fun _ => hr.le)
  change energy P (cov (2*v)) L ≤ energy P (cov (2*v)) (fun _ => rLen (meanAngle P)) at htrial
  dsimp only
  constructor
  · linarith only [htrial,he]
  intro eq
  have hcrit := constant_critical P v _ hp.1 hp.2 (fun K hK => by
    have := hmin hK
    change energy P (cov (2*v)) L ≤ energy P (cov (2*v)) K at this
    change energy P (cov (2*v)) _ ≤ energy P (cov (2*v)) K
    linarith only [this,eq,he])
  exact fun e k => ell_injective P ((hcrit e).trans (hcrit k).symm)

theorem lower_regular (v t : ℝ) (hp : 0 < t) (ht : t ≤ 2*π/7)
    (hmax : ∀ e, ell P e ≤ t) {L : Edge P → ℝ} (hL : ∀ e, 0 < L e) :
    let V := energy P (cov (2*v)) L / 2
    let B := Fintype.card T * regular (F v) t
    B ≤ V ∧ (V = B → ∀ e, ell P e = t) := by
  let K : Edge P → ℝ := fun _ => rLen t
  obtain ⟨hr,ha,_⟩ := rLen_properties v t hp ht
  have hang (s : SlotAt T) : dihedral P (Real.cosh ∘ K) s = t := congrFun ha s.2
  have hf (e) : theta P K e = (degree P e : ℝ)*t := by
    simp [theta,hang,degree]
  have hs := energy_support P (2*v) (L:=K) (K:=L) (fun _ => hr.le) (fun i => (hL i).le)
  rw [force_apply] at hs
  have hsum : (∑ e, ((degree P e : ℝ)*t-2*π)*rLen t) =
      (6*Fintype.card T*t-2*π*Fintype.card (Edge P))*rLen t := by
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.sum_mul,degree_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card (Edge P) : ℝ)]
  simp only [hf,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,K] at hs
  rw [hsum] at hs
  have he := trial_regular P v t hp ht
  have hn (e) : 0 ≤ (degree P e : ℝ)*t-2*π := by
    have := (div_le_iff₀ (deg_pos P e)).mp (hmax e)
    linarith
  have hnon (e) (_ : e ∈ Finset.univ) := mul_nonneg (hn e) (hL e).le
  have hh := Finset.sum_nonneg hnon
  dsimp only
  constructor
  · linarith only [hs,he,hh]
  intro eq e
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp
    (by linarith only [hs,he,hh,eq]) e (Finset.mem_univ _)
  rw [ell,div_eq_iff (deg_pos P e).ne']
  linarith only [(mul_eq_zero.mp hz).resolve_right (hL e).ne']

theorem regular_sandwich [Nonempty T] (v : ℝ) (sev : Seven P) {L : Edge P → ℝ}
    (hL : Equations P L) {e : Edge P} (he : ∀ k, degree P e ≤ degree P k) :
    let V := energy P (cov (2*v)) L / 2
    let A := Fintype.card T * regular (F v) (ell P e)
    let B := Fintype.card T * regular (F v) (meanAngle P)
    let C := ∀ j k, degree P j = degree P k
    (A ≤ V ∧ V ≤ B) ∧ (V = A ↔ C) ∧ (V = B ↔ C) := by
  have ht : ell P e ≤ 2*π/7 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    exact_mod_cast sev e
  have hmax (k) : ell P k ≤ ell P e := div_le_div_of_nonneg_left
    (by positivity) (deg_pos P e) (by exact_mod_cast he k)
  obtain ⟨ha,hac⟩ := lower_regular P v _ (ell_pos P e) ht hmax hL.1
  obtain ⟨hb,hbc⟩ := upper_regular P v sev hL
  have hh (hc : ∀ j k, degree P j = degree P k) : meanAngle P = ell P e := by
    have hT : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [meanAngle,div_eq_iff (by positivity : 6*(Fintype.card T : ℝ) ≠ 0),
      ← weighted_total P,← degree_sum P,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold ell
    rw [hc k e,mul_comm]
  dsimp only
  refine ⟨⟨ha,hb⟩,⟨fun h j k => ell_injective P ((hac h j).trans (hac h k).symm),fun hc => ?_⟩,
    hbc,fun hc => ?_⟩
  · rw [hh hc] at hb
    exact le_antisymm hb ha
  · rw [hh hc] at hb ⊢
    exact le_antisymm hb ha

end CFMPA.Volume
