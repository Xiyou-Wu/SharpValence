import Lean_Code.Proofs.Hessian.Floor
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform Hessian bounds. A signed arcsine chart is smooth even where
lengths vanish. Its derivative is bounded on a compact neighborhood
reaching the faces of the closed cube. The lower bound comes from the
quantitative inverse estimate at each positive point of that neighborhood. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMPA.Global CFMPA.Volume

private def core : Set Six := Metric.closedBall 0 10 ∩
  {x | 2 ≤ discr x ∧ ∀ i, cosh (x i) ≤ 10 ∧ angle x i ≤ 2*π/7}
private def tube : Set Six :=
  {x | 1 < discr x ∧ ∀ i, cosh (x i) < 28 ∧ angle x i < π/2}

private theorem disc_C1 : ContDiff ℝ 1 discr := by
  unfold discr Local.disc Gram.delta
  fun_prop

private theorem core_compact : IsCompact core := by
  apply (isCompact_closedBall (0 : Six) 10).inter_right
  simp only [setOf_and,setOf_forall]
  exact (isClosed_le continuous_const disc_C1.continuous).inter
    (isClosed_iInter fun i => (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le ((continuous_apply i).comp angle_cont) continuous_const))

private theorem tube_open : IsOpen tube := by
  simp only [tube,setOf_and,setOf_forall]
  exact (isOpen_lt continuous_const disc_C1.continuous).inter
    (isOpen_iInter_of_finite fun i => (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt ((continuous_apply i).comp angle_cont) continuous_const))

private theorem core_sub : core ⊆ tube := by
  intro x hx
  exact ⟨lt_of_lt_of_le (by norm_num) hx.2.1,fun i =>
    ⟨(hx.2.2 i).1.trans_lt (by norm_num),(hx.2.2 i).2.trans_lt (by linarith [pi_pos])⟩⟩

private theorem inv_core {β : Six} (hp : Pos7 β) : invLength β ∈ core := by
  let x := invLength β
  have ha := invLength_right (cube_of_pos7 hp)
  have he : x ∈ domain := ⟨invLength_pos (cube_of_pos7 hp),by
    change ∀ i, angle (invLength β) i ∈ _
    rw [ha]
    exact fun i => ⟨(hp i).1,(hp i).2.trans_lt (by linarith [pi_pos])⟩⟩
  have h : Pos7 (angle x) := by rwa [show angle x = β from ha]
  have hb := ordinary_bound x he h
  refine ⟨?_,(discr_floor x he h).le,fun i => ⟨hb i,(h i).2⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  change ‖x i‖ ≤ 10
  rw [Real.norm_eq_abs,abs_of_pos (he.1 i)]
  exact (self_le_sinh_iff.mpr (he.1 i).le).trans (le_trans
    (sub_nonneg.mp (by rw [cosh_sub_sinh]; positivity)) (hb i))

private def sineChart (x : Six) (i : Fin 6) :=
  sinh (x i) * √(discr x) / √(denom x i)
private def chart (x : Six) (i : Fin 6) := arcsin (sineChart x i)

private theorem abs_chart {x : Six} (hx : x ∈ tube) (i : Fin 6) :
    |sineChart x i| = sin (angle x i) := by
  have he : Local.disc (picks x i) = discr x := Local.disc_perm (cosh ∘ x) i
  have hd : 0 ≤ Local.disc (picks x i) := by rw [he]; exact zero_le_one.trans hx.1.le
  have hb (j) : 1 ≤ picks x i j := ch_ge _
  have hh : sin (angle x i) = √((picks x i 0)^2-1) * √(Local.disc (picks x i)) /
      √(denom x i) := Gram.sin_angle (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) hd
  rw [hh,he,show picks x i 0 = cosh (x i) by simp [picks,base_zero],← sinh_sq,
    sqrt_sq_eq_abs,sineChart,abs_div,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sqrt_nonneg _)]

private theorem chart_C1 {x : Six} (hx : x ∈ tube) : ContDiffAt ℝ 1 chart x := by
  apply contDiffAt_pi.mpr
  intro i
  have hc : 0 < cos (angle x i) := cos_pos_of_mem_Ioo
    ⟨lt_of_lt_of_le (by linarith [pi_pos]) (arccos_nonneg _),(hx.2 i).2⟩
  have hu : |sineChart x i| < 1 := by
    rw [abs_chart hx]
    nlinarith [sin_sq_add_cos_sq (angle x i),sq_pos_of_pos hc]
  have hh : 0 < denom x i := mul_pos
    (Gram.face_pos (ch_ge _) (ch_ge _) (ch_ge _)) (Gram.face_pos (ch_ge _) (ch_ge _) (ch_ge _))
  have hd : 0 < discr x := zero_lt_one.trans hx.1
  have hm : ContDiffAt ℝ 1 (fun y => denom y i) x := by
    unfold denom picks Gram.face
    fun_prop
  apply ContDiffAt.comp (g := arcsin) (f := fun y => sineChart y i)
  · apply Real.contDiffAt_arcsin <;> linarith [abs_lt.mp hu]
  · exact ((show ContDiffAt ℝ 1 (fun y : Six => sinh (y i)) x by fun_prop).mul
      (disc_C1.contDiffAt.sqrt hd.ne')).div (hm.sqrt hh.ne') (sqrt_pos.2 hh).ne'

private theorem chart_eq {x : Six} (hx : x ∈ tube) (hp : ∀ i, 0 < x i) : chart x = angle x := by
  funext i
  have hn : 0 ≤ sineChart x i :=
    div_nonneg (mul_nonneg (sinh_pos_iff.mpr (hp i)).le (sqrt_nonneg _)) (sqrt_nonneg _)
  rw [chart,← abs_of_nonneg hn,abs_chart hx]
  exact arcsin_sin ((neg_nonpos.mpr (half_pos pi_pos).le).trans (arccos_nonneg _)) (hx.2 i).2.le

private theorem deriv_eq {x : Six} (hx : x ∈ tube) (hp : ∀ i, 0 < x i) :
    fderiv ℝ angle x = fderiv ℝ chart x := by
  apply Filter.EventuallyEq.fderiv_eq
  have he : ∀ᶠ y : Six in 𝓝 x, ∀ i, 0 < y i := eventually_all.mpr fun i =>
    continuousAt_const.eventually_lt (continuous_apply i).continuousAt (hp i)
  filter_upwards [tube_open.eventually_mem hx,he] with y hy h
  exact (chart_eq hy h).symm

theorem uniform_hessian : ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
    ∀ β : Six, Pos7 β → (∀ i, invLength β i ≤ 10) ∧
    ∀ x : Six, (∀ i, 0 < x i) → ‖x - invLength β‖ ≤ δ → x ∈ domain ∧
    ∀ v : Six, c * Volume.sq v ≤ J x v v ∧ J x v v ≤ C * Volume.sq v := by
  obtain ⟨δ,hδ,ht⟩ := core_compact.exists_cthickening_subset_open tube_open core_sub
  have hc : ContinuousOn (fderiv ℝ chart) (Metric.cthickening δ core) := fun x hx =>
    ((chart_C1 (ht hx)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨B,hB⟩ := core_compact.cthickening.exists_bound_of_continuousOn hc
  let A := max B 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨δ,1/(6*10^6),6*A,hδ,by norm_num,by positivity,?_⟩
  intro β hp
  have hk := inv_core hp
  have hn : ‖invLength β‖ ≤ 10 := by simpa using hk.1
  refine ⟨fun i => (le_abs_self _).trans ((norm_le_pi_norm _ i).trans hn),?_⟩
  intro x hpos hdist
  have hx := Metric.mem_cthickening_of_dist_le x (invLength β) δ core hk (by rwa [dist_eq_norm])
  have ho := ht hx
  have hd : x ∈ domain := ⟨hpos, fun i => (Local.angle_iff_disc hpos i).mpr (zero_lt_one.trans ho.1)⟩
  refine ⟨hd,fun v => ⟨?_,?_⟩⟩
  · have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      coercive x hd (fun a => (ho.2 a).1.le) ho.1.le v i
    rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    unfold Volume.sq
    norm_num at hh
    linarith only [hh]
  · have he : ‖fderiv ℝ angle x‖ ≤ A := by
      rw [deriv_eq ho hpos]
      exact (hB _ hx).trans (le_max_left _ _)
    have hh (i : Fin 6) : v i * fderiv ℝ angle x v i ≤ A * Volume.sq v := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      have h1 : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
      have h2 : |fderiv ℝ angle x v i| ≤ A * ‖v‖ := (norm_le_pi_norm _ i).trans
        (((fderiv ℝ angle x).le_opNorm v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
      exact (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)).trans (by
        rw [mul_left_comm,← _root_.sq]
        exact mul_le_mul_of_nonneg_left (norm_sq_le _) hA.le)
    rw [J,if_pos hd]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans_eq (by simp [mul_assoc])

end CFMPA.Hessian
