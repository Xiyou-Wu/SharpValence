import Lean_Code.Proofs.Hessian.Closed

/-! R2 §10. The signed angle map is analytic near the length image
of the full closed cube. Its derivative and the derivative of the
signed inverse are mutual inverses, also on the boundary. -/
noncomputable section
namespace CFMPA.Hessian.Closed
open CFMPA.Global CFMPA.Volume CFMP7 Set Filter Topology Real
open scoped ContDiff

private theorem domain_length {β : Six} (hp : Pos7 β) :
    length β ∈ domain ∧ angle (length β) = β := by
  rw [length_pos hp]
  have hc := cube_of_pos7 hp
  refine ⟨⟨invLength_pos hc,?_⟩, invLength_right hc⟩
  rw [invLength_right hc]
  exact fun i => ⟨(hp i).1,(hp i).2.trans_lt (by linarith [pi_pos])⟩

private theorem disc_an : ContDiff ℝ ω discr := by
  unfold discr Local.disc Gram.delta
  fun_prop

theorem length_bounds {β : Six} (hb : β ∈ box) :
    length β ∈ orthant ∧ angle (length β) = β ∧ 2 ≤ discr (length β) ∧
    ∀ i, cosh (length β i) ≤ 10 := by
  haveI := dense_inner hb
  have hc : ContinuousAt length β := (length_analytic hb).continuousAt
  have he : ∀ᶠ u in 𝓝[inner] β, Pos7 u := (show ∀ᶠ u in 𝓝[inner] β, u ∈ inner from self_mem_nhdsWithin).mono fun _ hu => inside hu
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact ge_of_tendsto (((continuous_apply i).continuousAt.comp hc).continuousWithinAt
      (s := inner)) (he.mono fun _ hp => ((domain_length hp).1.1 i).le)
  · exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[inner] β)
      ((angle_cont.continuousAt.comp hc).continuousWithinAt) continuousWithinAt_id
      (he.mono fun _ hp => (domain_length hp).2)
  · refine ge_of_tendsto ((disc_an.continuous.continuousAt.comp hc).continuousWithinAt
      (s := inner)) (he.mono fun u hp => ?_)
    exact (discr_floor _ (domain_length hp).1 (by rwa [(domain_length hp).2])).le
  intro i
  refine le_of_tendsto ((continuous_cosh.continuousAt.comp
    ((continuous_apply i).continuousAt.comp hc)).continuousWithinAt (s := inner)) (he.mono fun u hp => ?_)
  exact ordinary_bound _ (domain_length hp).1 (by rwa [(domain_length hp).2]) i

def acute : Set Six := {x | 0 < discr x ∧ ∀ i, angle x i < π/2}
def signed (x : Six) (i : Fin 6) := arcsin (sinh (x i) * √(discr x) / √(denom x i))

theorem open_acute : IsOpen acute := by
  simp only [acute,setOf_and,setOf_forall]
  exact (isOpen_lt continuous_const disc_an.continuous).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp angle_cont) continuous_const)

theorem length_acute {β : Six} (hb : β ∈ box) : length β ∈ acute := by
  obtain ⟨_,he,hd,_⟩ := length_bounds hb
  exact ⟨by linarith, fun i => by rw [he]; exact (hb i).2.trans_lt (by linarith [pi_pos])⟩

private theorem sine_eq {x : Six} (ha : x ∈ acute) (hx : x ∈ orthant) (i : Fin 6) :
    sinh (x i) * √(discr x) / √(denom x i) = sin (angle x i) := by
  have he : Local.disc (picks x i) = discr x := Local.disc_perm (cosh ∘ x) i
  have hb (j) : 1 ≤ picks x i j := ch_ge _
  have hh : sin (angle x i) = √((picks x i 0)^2-1) * √(Local.disc (picks x i)) /
      √(denom x i) := Gram.sin_angle (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (show 0 ≤ Local.disc (picks x i) by rw [he]; exact ha.1.le)
  rw [hh,he,show picks x i 0 = cosh (x i) by simp [picks,base_zero],← sinh_sq,
    sqrt_sq (sinh_nonneg_iff.mpr (hx i))]

theorem signed_eq {x : Six} (ha : x ∈ acute) (hx : x ∈ orthant) : signed x = angle x := by
  ext i
  rw [signed,sine_eq ha hx]
  exact arcsin_sin ((neg_nonpos.mpr (half_pos pi_pos).le).trans (arccos_nonneg _)) (ha.2 i).le

theorem signed_analytic {β : Six} (hb : β ∈ box) : AnalyticAt ℝ signed (length β) := by
  let x := length β
  have ha := length_acute hb
  obtain ⟨hx,he,_,_⟩ := length_bounds hb
  apply ContDiffAt.analyticAt
  refine contDiffAt_pi.mpr fun i => ?_
  have hd : 0 < denom x i := mul_pos
    (Gram.face_pos (ch_ge _) (ch_ge _) (ch_ge _)) (Gram.face_pos (ch_ge _) (ch_ge _) (ch_ge _))
  have hm : ContDiffAt ℝ ω (fun y => denom y i) x := by unfold denom picks Gram.face; fun_prop
  have hu : |sin (β i)| < 1 := by
    have hc : 0 < cos (β i) := lt_trans (by norm_num) (cos_bound (hb i))
    nlinarith [sin_sq_add_cos_sq (β i),sq_pos_of_pos hc,sq_abs (sin (β i)),abs_nonneg (sin (β i))]
  have hf := ((show ContDiffAt ℝ ω (fun y : Six => sinh (y i)) x by fun_prop).mul
    (disc_an.contDiffAt.sqrt ha.1.ne')).div (hm.sqrt hd.ne') (sqrt_pos.2 hd).ne'
  apply ContDiffAt.comp _ _ hf
  change ContDiffAt ℝ ω arcsin (sinh (length β i) * √(discr (length β)) / √(denom (length β) i))
  rw [sine_eq ha hx,he]
  apply Real.contDiffAt_arcsin <;> linarith [abs_lt.mp hu]

theorem right {β : Six} (hb : β ∈ box) : signed (length β) = β :=
  (signed_eq (length_acute hb) (length_bounds hb).1).trans (length_bounds hb).2.1

theorem inverse {β : Six} (hb : β ∈ box) :
    Function.LeftInverse (fderiv ℝ signed (length β)) (fderiv ℝ length β) ∧
    Function.RightInverse (fderiv ℝ signed (length β)) (fderiv ℝ length β) := by
  haveI := dense_inner hb
  have hl : ContDiffAt ℝ 1 length β := (length_analytic hb).contDiffAt
  have hg : ContDiffAt ℝ 1 signed (length β) := (signed_analytic hb).contDiffAt
  have hh : ContDiffAt ℝ 1 (signed ∘ length) β := hg.comp _ hl
  have he : fderiv ℝ (signed ∘ length) β = ContinuousLinearMap.id ℝ Six := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[inner] β)
      ((hh.continuousAt_fderiv one_ne_zero).continuousWithinAt) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← fderiv_id (x := x)]
    exact Filter.EventuallyEq.fderiv_eq ((open_inner.eventually_mem hx).mono
      fun _ h => right (pos_sub (inside h)))
  rw [fderiv_comp _ (hg.differentiableAt one_ne_zero) (hl.differentiableAt one_ne_zero)] at he
  have li : Function.LeftInverse (fderiv ℝ signed (length β)) (fderiv ℝ length β) :=
    fun v => congrArg (fun A : Six →L[ℝ] Six => A v) he
  exact ⟨li,li.rightInverse_of_surjective (LinearMap.injective_iff_surjective.mp
    (show Function.Injective (fderiv ℝ length β).toLinearMap from li.injective))⟩

end CFMPA.Hessian.Closed
