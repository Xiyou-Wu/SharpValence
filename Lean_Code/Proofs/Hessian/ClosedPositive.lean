import Lean_Code.Proofs.Hessian.ClosedChart

/-! The symmetric positive derivative on the closed inverse image.
A coordinatewise coercivity estimate passes to every boundary stratum
by continuity, giving an explicit positive lower bound there. -/
noncomputable section
namespace CFMPA.Hessian.Closed
open CFMPA.Global CFMPA.Volume CFMP7 Set Filter Topology Real

def form (β v w : Six) := ∑ i, v i * fderiv ℝ signed (length β) w i

private theorem form_cont {β : Six} (hb : β ∈ box) (v w : Six) :
    ContinuousAt (fun b => form b v w) β := by
  have hc : ContinuousAt (fderiv ℝ signed) (length β) :=
    (show ContDiffAt ℝ 1 signed (length β) from (signed_analytic hb).contDiffAt).continuousAt_fderiv
      one_ne_zero
  have he := hc.comp (length_analytic hb).continuousAt
  have hh : Continuous (fun A : Six →L[ℝ] Six => ∑ i, v i * A w i) :=
    continuous_finset_sum _ (fun i _ =>
      continuous_const.mul ((continuous_apply i).comp (continuous_id.clm_apply continuous_const)))
  exact hh.continuousAt.comp he

private theorem form_pos {β : Six} (hp : Pos7 β) (v w : Six) :
    form β v w = J (length β) v w ∧ length β ∈ domain := by
  have hb := pos_sub hp
  have hx : ∀ i, 0 < length β i := by rw [length_pos hp]; exact invLength_pos (cube_of_pos7 hp)
  have he := (length_bounds hb).2.1
  have hm : length β ∈ domain := ⟨hx,by
    rw [he];exact fun i => ⟨(hp i).1,(hp i).2.trans_lt (by linarith [pi_pos])⟩⟩
  have hh : signed =ᶠ[𝓝 (length β)] angle := by
    have hu : ∀ᶠ x in 𝓝 (length β), ∀ i, 0 < x i :=
      eventually_all.mpr fun i => continuousAt_const.eventually_lt (continuous_apply i).continuousAt (hx i)
    filter_upwards [open_acute.eventually_mem (length_acute hb),hu] with x ha hu
    exact signed_eq ha (fun i => (hu i).le)
  exact ⟨by rw [form,hh.fderiv_eq,J,if_pos hm],hm⟩

theorem symmetry {β : Six} (hb : β ∈ box) (v w : Six) : form β v w = form β w v := by
  haveI := dense_inner hb
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[inner] β)
    (form_cont hb v w).continuousWithinAt (form_cont hb w v).continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with b h
  obtain ⟨e,hm⟩ := form_pos (inside h) v w
  rw [e,(form_pos (inside h) w v).1,J,J,if_pos hm,if_pos hm]
  exact jacobian_symm _ hm _ _

theorem coordinate {β : Six} (hb : β ∈ box) (v : Six) (i : Fin 6) :
    (1/10^6:ℝ) * (v i)^2 ≤ form β v v := by
  haveI := dense_inner hb
  refine ge_of_tendsto ((form_cont hb v v).continuousWithinAt (s := inner)) ?_
  filter_upwards [self_mem_nhdsWithin] with b h
  obtain ⟨e,hm⟩ := form_pos (inside h) v v
  obtain ⟨_,_,hd,hu⟩ := length_bounds (pos_sub (inside h))
  rw [e]
  exact coercive _ hm (fun j => (hu j).trans (by norm_num)) ((by norm_num : (1:ℝ) ≤ 2).trans hd) _ _

theorem positive {β : Six} (hb : β ∈ box) {v : Six} (hv : v ≠ 0) : 0 < form β v v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  exact lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_ne_zero hi)) (coordinate hb v i)

end CFMPA.Hessian.Closed
