import Lean_Code.Proofs.Volume.RegularTaylor

/-! R2 lines 2307–2311. At fixed total dihedral angle the regular
simplex has maximal volume. Jensen's inequality then compares the
individual regular tetrahedra with their overall mean. -/
noncomputable section
namespace CFMPA.Volume
open CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Global CFMPA.Density Set Filter Topology Real
open scoped Classical

def blockMean (x : Six) := (∑ i, angle x i) / 6

theorem regular_angle_bound (r : ℝ) (i : I) : angle (diag r) i ≤ π/3 := by
  let a := cosh r
  have ha : 1 ≤ a := Local.cosh_ge _
  have hd := Gram.face_pos ha ha ha
  change arccos (Gram.num a a a a a a / √(Gram.face a a a * Gram.face a a a)) ≤ _
  rw [← pow_two,Real.sqrt_sq hd.le]
  apply le_trans _ (arccos_cos (by positivity : 0 ≤ π/3) (by linarith [pi_pos])).le
  apply arccos_le_arccos
  rw [cos_pi_div_three,le_div_iff₀ hd]
  unfold Gram.face Gram.num
  nlinarith [sq_nonneg (a+1)]

theorem total_angle_bound {x : Six} (hx : x ∈ Hessian.domain) :
    (∑ i, angle x i) ≤ 2*π := by
  by_contra! h
  let s := (∑ i, angle x i) - 2*π
  have hs : 0 < s := sub_pos.mpr h
  obtain ⟨r,hr⟩ := exists_gt (max 0 ((evalAngle x x - cov 0 x) / s))
  have hr0 := (le_max_left _ _).trans_lt hr
  have hl := (div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hr)
  have hy : diag r ∈ orthant := fun _ => hr0.le
  have h1 := cov_support 0 (show x ∈ orthant from fun i => (hx.1 i).le) hy
  have h2 := cov_support 0 hy (show (0:Six) ∈ orthant from fun _ => le_rfl)
  have hm : (∑ i, angle (diag r) i) ≤ 2*π := by
    have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => regular_angle_bound r i
    norm_num [I] at hu
    linarith
  rw [map_sub,angleForm_apply,angleForm_apply] at h1
  rw [zero_sub,map_neg,angleForm_apply,cov_zero] at h2
  simp only [diag,← Finset.mul_sum] at h1 h2
  unfold s evalAngle at hl
  linarith only [h1,h2,hl,mul_le_mul_of_nonneg_left hm hr0.le]

theorem blockMean_mem {x : Six} (hx : x ∈ Hessian.domain) :
    blockMean x ∈ Ioo (0:ℝ) (π/3) := by
  have ht : Tendsto (fun s : ℝ => angle x + diag s) (𝓝[>] 0) (𝓝 (angle x)) := by
    have hz : diag 0 = 0 := rfl
    simpa [hz] using ((show Continuous (fun s : ℝ => angle x + diag s) by
      unfold diag;fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨s,hs,y,hy,he⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    (ht.eventually (Hessian.angle_image_open.eventually_mem (Set.mem_image_of_mem _ hx)))).exists
  have hb := total_angle_bound hy
  rw [he] at hb
  simp only [Pi.add_apply,diag,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hb
  exact ⟨div_pos (Finset.sum_pos (fun i _ => (hx.2 i).1) Finset.univ_nonempty)
    (by norm_num),by unfold blockMean;linarith⟩

theorem maximum_volume {x : Six} (hx : x ∈ Hessian.domain) :
    blockVolume x ≤ R (blockMean x) := by
  let t := blockMean x
  have ht := blockMean_mem hx
  let y := Hessian.invLength (diag t)
  have hc : diag t ∈ Hessian.cube := fun _ => ht
  have ha : angle y = diag t := Hessian.invLength_right hc
  have hy : y ∈ Hessian.domain := by
    refine ⟨Hessian.invLength_pos hc,?_⟩
    rw [ha]
    exact fun _ => ⟨ht.1,ht.2.trans (by linarith [pi_pos])⟩
  have he : evalAngle y y = evalAngle x y := by
    have hl (i : I) : y i = rLen t := inv_diag t i 0
    simp only [evalAngle,ha,hl,diag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
    dsimp only [t,blockMean]
    ring
  change blockVolume x ≤ blockVolume y
  have hu := normalized_unique Oct.v8 blockVolume blockVolume_deriv Oct.regular_limit
  rw [hu hx,hu hy,dualValue,dualValue,he]
  have h := cov_support (2*Oct.v8) (show x ∈ orthant from fun i => (hx.1 i).le)
    (show y ∈ orthant from fun i => (hy.1 i).le)
  rw [map_sub,angleForm_apply,angleForm_apply] at h
  unfold evalAngle
  linarith

theorem regular_strict_concave : StrictConcaveOn ℝ (Ioo 0 (π/3)) R :=
  strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _)
    (fun _ h => (regular_derivatives h).1.continuousAt.continuousWithinAt)
    (fun _ h => (regular_second h).2)

variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

theorem geometric_upper [Nonempty T] {L : Edge P → ℝ} (g : Geometry P L) :
    let m := fun t => blockMean (pull P L t)
    6 * (∑ t, m t) = 2*π*Fintype.card (Edge P) ∧
    physical P L ≤ ∑ t, R (m t) ∧
    (∑ t, R (m t)) ≤ Fintype.card T * R (meanAngle P) := by
  let m := fun t => blockMean (pull P L t)
  have hx (t) : pull P L t ∈ Hessian.domain :=
    ⟨fun _ => g.1 _,fun i => g.2.choose.angles (t,i)⟩
  have he : 6 * (∑ t, m t) = 2*π*Fintype.card (Edge P) := by
    have h := form_solution P (geometry_equations P g).2 (fun _ => 1)
    simp only [angleForm_apply,pull,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
    unfold m blockMean
    rw [← Finset.sum_div,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0)]
    exact h
  refine ⟨he,Finset.sum_le_sum (fun t _ => maximum_volume (hx t)),?_⟩
  have hN : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hj := regular_strict_concave.concaveOn.le_map_centerMass (t := Finset.univ)
    (w := fun _ => (1:ℝ)) (p := m) (fun _ _ => zero_le_one)
    (by simpa using hN) (fun t _ => blockMean_mem (hx t))
  simp only [Finset.centerMass,Function.comp_apply,one_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,smul_eq_mul] at hj
  rw [show (Fintype.card T : ℝ)⁻¹ * (∑ t, m t) = meanAngle P by
    rw [meanAngle,← he]; field_simp] at hj
  exact (inv_mul_le_iff₀ hN).mp hj

end CFMPA.Volume
