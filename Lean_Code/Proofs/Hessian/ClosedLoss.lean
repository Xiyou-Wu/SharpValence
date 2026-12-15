import Lean_Code.Proofs.Hessian.Orthant
import Lean_Code.Proofs.Hessian.ClosedPositive
import Lean_Code.Proofs.Hessian.Disagreement

/-! R2, L2532–2547. The two-sided estimate reaches all faces in
both variables. Taylor's integral identity also holds on each face. -/
noncomputable section
namespace CFMPA.Hessian.Closed
open CFMPA.Global CFMPA.Volume Set Filter Topology Real

private theorem close_bound {X : Type} [TopologicalSpace X] {x : X} {s : Set X}
    (hs : (𝓝[s] x).NeBot) {f g : X → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    {c C : ℝ} (h : ∀ t ∈ s, c * f t ≤ g t ∧ g t ≤ C * f t) :
    c * f x ≤ g x ∧ g x ≤ C * f x := by
  haveI := hs
  have hh : ∀ᶠ t in 𝓝[s] x, c * f t ≤ g t ∧ g t ≤ C * f t :=
    (show ∀ᶠ t in 𝓝[s] x, t ∈ s from self_mem_nhdsWithin).mono h
  exact ⟨le_of_tendsto_of_tendsto ((continuousAt_const.mul hf).continuousWithinAt)
    hg.continuousWithinAt (hh.mono fun _ a => a.1),
    le_of_tendsto_of_tendsto hg.continuousWithinAt ((continuousAt_const.mul hf).continuousWithinAt)
      (hh.mono fun _ a => a.2)⟩

private theorem obj_cont (v : ℝ) :
    Continuous (fun p : Six × Six => obj (cov (2*v)) p.1 p.2) := by
  unfold obj
  have := cov_cont (2*v)
  fun_prop

private theorem sq_cont : Continuous Volume.sq := by unfold Volume.sq; fun_prop

private theorem close_y (b : Six) (x : Six) {c C : ℝ} (v : ℝ)
    (h : ∀ z : Six, (∀ i, 0 < z i) → (∀ i, z i ≤ 10) →
      c * Volume.sq (z-x) ≤ obj (cov (2*v)) b z - obj (cov (2*v)) b x ∧
      obj (cov (2*v)) b z - obj (cov (2*v)) b x ≤ C * Volume.sq (z-x))
    (y : Six) (hy : ∀ i, y i ∈ Icc (0:ℝ) 10) :
    c * Volume.sq (y-x) ≤ obj (cov (2*v)) b y - obj (cov (2*v)) b x ∧
    obj (cov (2*v)) b y - obj (cov (2*v)) b x ≤ C * Volume.sq (y-x) := by
  let s := Set.univ.pi (fun _ : Fin 6 => Ioo (0:ℝ) 10)
  have hy' : (𝓝[s] y).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    unfold s
    rw [closure_pi_set]
    intro i _
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 10)]
    exact hy i
  have hc : Continuous (fun z : Six => Volume.sq (z-x)) := sq_cont.comp (continuous_id.sub continuous_const)
  have hg : Continuous (fun z : Six => obj (cov (2*v)) b z - obj (cov (2*v)) b x) :=
    ((obj_cont v).comp (show Continuous (fun z : Six => (b,z)) by fun_prop)).sub continuous_const
  exact close_bound (c:=c) (C:=C) hy' hc.continuousAt hg.continuousAt
    (fun z hz => h z (fun i => (hz i trivial).1) (fun i => (hz i trivial).2.le))

theorem quadratic : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ β ∈ box, (∀ i, length β i ∈ Icc (0:ℝ) 10) ∧
      ∀ y : Six, (∀ i, y i ∈ Icc (0:ℝ) 10) → ∀ v : ℝ,
      let x := length β
      let F := obj (cov (2*v)) β y - obj (cov (2*v)) β x
      c * Volume.sq (y-x) ≤ F ∧ F ≤ C * Volume.sq (y-x) := by
  obtain ⟨c,C,hc,hC,h⟩ := uniform_quadratic
  refine ⟨c,C,hc,hC,?_⟩
  intro β hb
  haveI := dense_inner hb
  have hl := (length_analytic hb).continuousAt
  constructor
  · intro i
    have hh : ContinuousAt (fun b => length b i) β := (continuous_apply i).continuousAt.comp hl
    refine ⟨(length_bounds hb).1 i,le_of_tendsto (hh.continuousWithinAt (s:=inner)) ?_⟩
    filter_upwards [self_mem_nhdsWithin] with b hbi
    rw [length_pos (inside hbi)]
    exact (h b (inside hbi)).1 i
  intro y hy v
  have hf : ContinuousAt (fun b => Volume.sq (y-length b)) β :=
    sq_cont.continuousAt.comp (continuousAt_const.sub hl)
  have hg : ContinuousAt (fun b => obj (cov (2*v)) b y - obj (cov (2*v)) b (length b)) β := by
    have h₁ : ContinuousAt (fun b => (b,y)) β := continuousAt_id.prodMk continuousAt_const
    have h₂ : ContinuousAt (fun b => (b,length b)) β := continuousAt_id.prodMk hl
    have h₃ := (obj_cont v).continuousAt.comp h₁
    have h₄ := (obj_cont v).continuousAt.comp h₂
    have h₅ := h₃.sub h₄
    exact h₅
  refine close_bound (c:=c) (C:=C) (dense_inner hb) hf hg ?_
  intro b hbi
  rw [length_pos (inside hbi)]
  exact close_y b (invLength b) (c:=c) (C:=C) v
    (fun z hz hz' => (h b (inside hbi)).2 z hz hz' v) y hy

theorem integral {β : Six} (hb : β ∈ box) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ orthant, ‖y-length β‖ < δ → ∀ v : ℝ,
      let x := length β
      let h := y-x
      obj (cov (2*v)) β y - obj (cov (2*v)) β x =
        (∫ t in (0:ℝ)..1, (1-t) * ∑ i, h i * fderiv ℝ signed (x+t • h) h i) / 2 := by
  let x := length β
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff_ball.mp
    ((open_acute.eventually_mem (length_acute hb)).and (signed_analytic hb).eventually_analyticAt)
  refine ⟨δ,hδ,?_⟩
  intro y hy hd v
  let h := y-x
  let z (t : ℝ) := x+t • h
  have zm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ orthant := by
    intro i
    simp only [z,h,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ x i from (length_bounds hb).1 i),
      mul_nonneg ht.1 (hy i)]
  have za (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ acute ∧ ContDiffAt ℝ 1 signed (z t) := by
    have H : z t ∈ Metric.ball x δ := by
      rw [Metric.mem_ball,dist_eq_norm,show z t - x = t • h by unfold z; abel,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hd
    exact ⟨(ha _ H).1,(ha _ H).2.contDiffAt⟩
  let dot (u : Six) := ∑ i, h i * u i
  let F (t : ℝ) := cov (2*v) (z t) + (1-t)*dot (signed (z t))
  let D (t : ℝ) := (1-t)*dot (fderiv ℝ signed (z t) h)
  have hc : Continuous dot := by unfold dot; fun_prop
  have hz : Continuous z := by unfold z; fun_prop
  have C : ContinuousOn F (Icc 0 1) := by
    refine fun t ht => ContinuousAt.continuousWithinAt ?_
    exact ((cov_cont _).comp hz).continuousAt.add ((continuousAt_const.sub continuousAt_id).mul
      (hc.continuousAt.comp ((za t ht).2.continuousAt.comp hz.continuousAt)))
  have dC : ContinuousOn D (Icc 0 1) := by
    refine fun t ht => ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.sub continuousAt_id).mul (hc.continuousAt.comp
      ((((za t ht).2.continuousAt_fderiv one_ne_zero).comp hz.continuousAt).clm_apply continuousAt_const))
  have dF (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have ht' := Ioo_subset_Icc_self ht
    have dz : HasDerivAt z h t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const h).const_add x)
    have dc := (cov_deriv_within (2*v) _ (zm t ht')).comp_hasDerivAt t dz
      ((isOpen_Ioo.eventually_mem ht).mono fun u hu => zm u (Ioo_subset_Icc_self hu))
    have ds := ((za t ht').2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dz
    have dd : HasDerivAt (fun u => dot (signed (z u))) (dot (fderiv ℝ signed (z t) h)) t :=
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp ds i).const_mul (h i)
    have eq : angleForm (z t) h = dot (signed (z t)) := by
      rw [signed_eq (za t ht').1 (zm t ht'),angleForm_apply]
    have df := dc.add (((hasDerivAt_id' t).const_sub 1).mul dd)
    rw [eq] at df
    convert df using 1
    unfold D
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C dF
    (dC.intervalIntegrable_of_Icc zero_le_one)
  change obj (cov (2*v)) β y - obj (cov (2*v)) β x = (∫ t in (0:ℝ)..1, D t) / 2
  rw [H]
  simp only [F,z,one_smul,zero_smul,add_zero,h,add_sub_cancel,sub_self,zero_mul,sub_zero,
    one_mul,show signed x = β from right hb,dot,obj,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

end CFMPA.Hessian.Closed
