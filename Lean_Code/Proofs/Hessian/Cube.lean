import Lean_Code.Proofs.Hessian.Trial
import Lean_Code.Proofs.Hessian.Positive
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Continuation of the local inverse to the whole positive angle cube
(0,π/3)⁶, including the range needed by R2 §10. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global
open scoped ContDiff

def cube : Set Six := {β | ∀ i, β i ∈ Ioo 0 (π/3)}
def invLength (β : Six) (i : Fin 6) := arcosh (recover β i)

theorem invLength_left (L : Six) (h : L ∈ domain) : invLength (angle L) = L := by
  ext i
  rw [invLength, recover_block L h.1 h.2, arcosh_cosh (h.1 i).le]

theorem angle_image_open : IsOpen (angle '' domain) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨L,hL,rfl⟩
  let A := fderiv ℝ angle L
  have hi : Function.Injective A.toLinearMap := jacobian_injective L hL
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt angle e.toContinuousLinearMap L :=
    (smooth L hL.2).hasStrictFDerivAt (by norm_num)
  rw [← hd.map_nhds_eq_of_equiv]
  exact image_mem_map (open_domain.mem_nhds hL)

private theorem law_gt {a b c : ℝ} (ha : 1/2 < a) (hb : 1/2 < b) (hc : 1/2 < c)
    (hd : 0 < (1-a^2)*(1-b^2)) : 1 < law a b c := by
  have hab : 1/4 < a*b := by nlinarith
  have hp : (1-a^2)*(1-b^2) < (a*b+c)^2 := by
    have hu := mul_lt_mul_of_pos_right hab (show 0 < c by linarith)
    nlinarith [sq_pos_of_pos (sub_pos.mpr ha), sq_pos_of_pos (sub_pos.mpr hb),
      sq_pos_of_pos (sub_pos.mpr hc)]
  rw [law, one_lt_div (Real.sqrt_pos.mpr hd)]
  exact (Real.sqrt_lt' (by linarith)).mpr hp

private def link (i j k : Fin 6) (β : Six) := law (cos (β i)) (cos (β j)) (cos (β k))

private theorem cos_range {β : Six} (h : β ∈ cube) (i) :
    1/2 < cos (β i) ∧ 0 < 1 - cos (β i)^2 := by
  have hpi : β i < π := (h i).2.trans (by linarith [pi_pos])
  constructor
  · rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (h i).1.le (by linarith [pi_pos]) (h i).2
  · rw [← Real.sin_sq]
    exact sq_pos_of_pos (sin_pos_of_pos_of_lt_pi (h i).1 hpi)

private theorem link_gt {β : Six} (h : β ∈ cube) (i j k) : 1 < link i j k β :=
  law_gt (cos_range h i).1 (cos_range h j).1 (cos_range h k).1
    (mul_pos (cos_range h i).2 (cos_range h j).2)

private theorem law_smooth {β : Six} {a b c : Six → ℝ}
    (ha : ContDiffAt ℝ ω a β) (hb : ContDiffAt ℝ ω b β) (hc : ContDiffAt ℝ ω c β)
    (hd : 0 < (1 - (a β)^2)*(1 - (b β)^2)) :
    ContDiffAt ℝ ω (fun x => law (a x) (b x) (c x)) β := by
  have h : ContDiffAt ℝ ω (fun x => (1 - (a x)^2)*(1 - (b x)^2)) β :=
    (contDiffAt_const.sub (ha.pow 2)).mul (contDiffAt_const.sub (hb.pow 2))
  exact ((ha.mul hb).add hc).div (h.sqrt hd.ne') (sqrt_pos.mpr hd).ne'

private theorem link_smooth {β : Six} (h : β ∈ cube) (i j k) :
    ContDiffAt ℝ ω (link i j k) β := by
  have hc (i) : ContDiffAt ℝ ω (fun x : Six => cos (x i)) β := by fun_prop
  exact law_smooth (hc i) (hc j) (hc k) (mul_pos (cos_range h i).2 (cos_range h j).2)

private theorem recover_spec {β : Six} (h : β ∈ cube) (i) :
    1 < recover β i ∧ ContDiffAt ℝ ω (fun x => recover x i) β := by
  let v := Slot.perm (Flags.pick i)
  let a := link i (v 1) (v 2)
  let b := link i (v 3) (v 4)
  let c := link (v 1) (v 3) (v 5)
  have ha : 1 < a β := link_gt h _ _ _
  have hb : 1 < b β := link_gt h _ _ _
  have hc : 1 < c β := link_gt h _ _ _
  have hd : 0 < (1 - (a β)^2)*(1 - (b β)^2) :=
    mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  change 1 < law (a β) (b β) (c β) ∧ ContDiffAt ℝ ω (fun x => law (a x) (b x) (c x)) β
  exact ⟨law_gt (by linarith) (by linarith) (by linarith) hd,
    law_smooth (link_smooth h _ _ _) (link_smooth h _ _ _) (link_smooth h _ _ _) hd⟩

theorem invLength_pos {β : Six} (h : β ∈ cube) (i) : 0 < invLength β i :=
  arcosh_pos (recover_spec h i).1

theorem invLength_analytic {β : Six} (h : β ∈ cube) : AnalyticAt ℝ invLength β := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  exact (Real.contDiffAt_arcosh (recover_spec h i).1).comp β (recover_spec h i).2

theorem cube_open : IsOpen cube := by
  simp only [cube,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem cube_connected : IsPreconnected cube := by
  have h : Convex ℝ (Set.univ.pi (fun _ : Fin 6 => Ioo (0 : ℝ) (π/3))) :=
    convex_pi fun _ _ => convex_Ioo _ _
  simpa [cube,Set.pi] using h.isPreconnected

theorem invLength_right {β : Six} (h : β ∈ cube) : angle (invLength β) = β := by
  let bad : Set Six := {b | b ∈ cube ∧ angle (invLength b) ≠ b}
  have op : IsOpen bad := by
    apply isOpen_iff_mem_nhds.mpr
    rintro b ⟨hb,hne⟩
    have hc : ContinuousAt (fun x => angle (invLength x) - x) b :=
      (angle_cont.continuousAt.comp (invLength_analytic hb).continuousAt).sub continuousAt_id
    filter_upwards [cube_open.eventually_mem hb, hc.eventually_ne (sub_ne_zero.mpr hne)]
      with x hx h'
    exact ⟨hx, sub_ne_zero.mp h'⟩
  have dis : Disjoint (angle '' domain) bad := by
    rw [Set.disjoint_left]
    rintro _ ⟨L,hL,rfl⟩ ⟨_,hne⟩
    exact hne (congrArg angle (invLength_left L hL))
  have hs : cube ⊆ angle '' domain ∪ bad := by
    intro b hb
    by_cases he : angle (invLength b) = b
    · refine Or.inl ⟨invLength b,⟨invLength_pos hb,?_⟩,he⟩
      rw [he]
      exact fun i => ⟨(hb i).1,(hb i).2.trans (by linarith [pi_pos])⟩
    · exact Or.inr ⟨hb,he⟩
  have hx : (cube ∩ angle '' domain).Nonempty := by
    have hd : Tendsto diag (𝓝[>] 0) (𝓝 0) :=
      (show Continuous diag by unfold diag; fun_prop).continuousWithinAt
    obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (π/3) from
      Ioo_mem_nhdsGT (by positivity)).and (hd.eventually minus_solution)).exists
    obtain ⟨_,heq,hm⟩ := he (fun _ => ht.1)
    exact ⟨diag t, fun _ => ht, minus (diag t),hm,heq⟩
  obtain ⟨x,hx,rfl⟩ := cube_connected.subset_left_of_subset_union angle_image_open op dis hs hx h
  exact congrArg angle (invLength_left x hx)

end CFMPA.Hessian
