import Lean_Code.Proofs.Local.Average
import Lean_Code.Proofs.Hessian.Origin
import Mathlib.Topology.MetricSpace.Contracting

/-! A short route to uniform length control for sufficiently large valence.
Use the smooth extension at zero, before restricting back to positive lengths.
The defect vanishes on each coordinate hyperplane. This is crucial when
individual valences are much larger than the minimum valence. -/
noncomputable section
namespace CFMPA.Local
open CFMPA.Global CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Cell Real
open Set Filter Topology Metric

theorem small_defect :
    ∃ (r : ℝ) (d : Six → Six), 0 < r ∧
      (∀ L, ‖L‖ ≤ r → (∀ i, 0 < L i) → d L = L - angle L) ∧
      (∀ i L, L i = 0 → d L i = 0) ∧
      (∀ L K, ‖L‖ ≤ r → ‖K‖ ≤ r → ‖d L - d K‖ ≤ (1/2 : ℝ) * ‖L-K‖) := by
  obtain ⟨g,hs,hid,hg,hz⟩ := CFMPA.Hessian.smooth_extension
  let d : Six → Six := id - g
  have hd : HasStrictFDerivAt d (0 : Six →L[ℝ] Six) 0 := by
    have hl := (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : Six)).sub (hs.hasStrictFDerivAt (by norm_num))
    have he : ContinuousLinearMap.id ℝ Six - fderiv ℝ g 0 = 0 := by
      ext v i
      simp [hid]
    rwa [he] at hl
  have h := hd.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨u,hu,v,hv,hh⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (inter_mem hu hv) hg)
  have he {L : Six} (hl : ‖L‖ ≤ r) := hsub (show L ∈ closedBall (0 : Six) r by
    simpa [mem_closedBall, dist_zero_right] using hl)
  refine ⟨r,d,hr,fun L hl hp => ?_,fun i L hL => ?_, fun L K hl hk => ?_⟩
  · exact congrArg (fun x => L - x) ((he hl).2 hp)
  · simp [d,hL,hz i L hL]
  · have hs' := hh (show (L,K) ∈ u ×ˢ v from ⟨(he hl).1.1,(he hk).1.2⟩)
    simpa using hs'

private theorem coord_bound {d : Six → Six} {r : ℝ}
    (hz : ∀ i L, L i = 0 → d L i = 0)
    (hd : ∀ L K, ‖L‖ ≤ r → ‖K‖ ≤ r → ‖d L - d K‖ ≤ (1/2 : ℝ) * ‖L-K‖)
    {L : Six} (hl : ‖L‖ ≤ r) (i : Fin 6) : |d L i| ≤ (1/2 : ℝ) * |L i| := by
  let K := Function.update L i 0
  have hk : ‖K‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hl)).mpr fun j => ?_
    by_cases h : j = i
    · simpa [K,h] using (norm_nonneg L).trans hl
    · simpa [K,h] using (norm_le_pi_norm L j).trans hl
  have he : ‖L - K‖ ≤ |L i| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_
    by_cases h : j = i
    · simp [K,h]
    · simp [K,h]
  have h := ((norm_le_pi_norm (d L - d K) i).trans (hd L K hl hk)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  simpa only [Pi.sub_apply,hz i K (Function.update_self _ _ _), sub_zero, Real.norm_eq_abs] using h

variable {T : Type} [Fintype T] (P : Pairing T)

theorem contract_solution {d : Six → Six} {r : ℝ} (hr : 0 < r)
    (ha : ∀ L, ‖L‖ ≤ r → (∀ i, 0 < L i) → d L = L - angle L)
    (hz : ∀ i L, L i = 0 → d L i = 0)
    (hd : ∀ L K, ‖L‖ ≤ r → ‖K‖ ≤ r → ‖d L - d K‖ ≤ (1/2 : ℝ) * ‖L-K‖)
    (hs : ∀ e, ell P e ≤ r/2) :
    ∃ L : Edge P → ℝ, (∀ e, 0 < L e) ∧ (∀ e, L e ≤ 2 * ell P e) ∧
      ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) = 2 * π := by
  classical
  letI : Fintype (Edge P) := Fintype.ofSurjective _ (onto P)
  let S := closedBall (0 : Edge P → ℝ) r
  let f (L : Edge P → ℝ) (s : SlotAt T) := d (pull P L s.1) s.2
  let F (L : Edge P → ℝ) (e : Edge P) := ell P e + mean P (f L) e
  have hp (L : Edge P → ℝ) (t : T) : ‖pull P L t‖ ≤ ‖L‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm L _
  have hn {L : Edge P → ℝ} (h : L ∈ S) : ‖L‖ ≤ r := by
    simpa [S,mem_closedBall, dist_zero_right] using h
  have hb (L : Edge P → ℝ) (hL : L ∈ S) (e) : |mean P (f L) e| ≤ 1/2 * |L e| := by
    apply mean_abs_le
    intro s h
    have he : read P s = e := (Finset.mem_filter.mp h).2
    rw [← he]
    exact coord_bound hz hd ((hp L s.1).trans (hn hL)) s.2
  have hF : MapsTo F S S := by
    intro L hL
    rw [mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun e => ?_
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (ell_pos P e)]
    have he := (norm_le_pi_norm L e).trans (hn hL)
    rw [Real.norm_eq_abs] at he
    linarith only [hs e, hb L hL e, he]
  have hc : ContractingWith (1/2) (MapsTo.restrict F S S hF) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x.val) (F y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    norm_num
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
    simp only [Pi.sub_apply,F,add_sub_add_left_eq_sub,Real.norm_eq_abs,← mean_sub]
    apply mean_abs_le
    intro s _
    have hl := hd _ _ ((hp x.val s.1).trans (hn x.property)) ((hp y.val s.1).trans (hn y.property))
    have hxy : ‖pull P x.val s.1 - pull P y.val s.1‖ ≤ ‖x.val - y.val‖ := hp (x.val - y.val) s.1
    have hw := ((norm_le_pi_norm _ s.2).trans hl).trans
      (mul_le_mul_of_nonneg_left hxy (by norm_num))
    simpa only [Pi.sub_apply,Real.norm_eq_abs,f] using hw
  obtain ⟨L,hL,hfix,-⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hF hc
    (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have he (e) : ell P e + mean P (f L) e = L e := congrFun hfix e
  have pos (e) : 0 < L e := by
    by_contra! h
    have h' := hb L hL e
    rw [abs_of_nonpos h] at h'
    linarith only [abs_le.mp h',ell_pos P e,he e,h]
  refine ⟨L,pos,fun e => ?_,fun e => ?_⟩
  · have h' := hb L hL e
    rw [abs_of_pos (pos e)] at h'
    linarith only [abs_le.mp h',he e]
  · have hsum : (∑ s ∈ slots P e, f L s) = degree P e * L e -
        ∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s := by
      calc
        _ = ∑ s ∈ slots P e, (L e - dihedral P (Real.cosh ∘ L) s) := by
          refine Finset.sum_congr rfl fun s h => ?_
          have hse : read P s = e := (Finset.mem_filter.mp h).2
          unfold f
          rw [ha _ ((hp _ _).trans (hn hL)) (fun _ => pos _),← hse]
          rfl
        _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]; rfl
    have hh := he e
    rw [ell,mean,hsum,← add_div,div_eq_iff (deg_pos P e).ne'] at hh
    linarith

end CFMPA.Local
