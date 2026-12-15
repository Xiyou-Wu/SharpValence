import Lean_Code.Proofs.Global.Chamber

/-! A bounded hyperbolic displacement extends to the identity on the
ideal boundary. No Lipschitz condition is needed for the argument. -/
noncomputable section
namespace CFMPA.Chamber
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Real
open scoped Classical
variable {I : Type} {n : I → V4}

def extension (f : wallRegion n → wallRegion n) (x : Space) :=
  if h : x ∈ klein '' wallRegion n then klein (f ⟨h.choose,h.choose_spec.1⟩).val else x

theorem finite_value (f : wallRegion n → wallRegion n) (x : wallRegion n) :
    extension f (klein x.val) = klein (f x).val := by
  have h : klein x.val ∈ klein '' wallRegion n := ⟨_,x.property,rfl⟩
  rw [extension,dif_pos h]
  exact congrArg (fun q : wallRegion n => klein (f q).val)
    (Subtype.ext (klein_inj h.choose_spec.2))

theorem extension_on (f : wallRegion n → wallRegion n) (hf : Continuous f) :
    ContinuousOn (extension f) (klein '' wallRegion n) := by
  let D := klein '' wallRegion n
  let g : D → wallRegion n := fun x => ⟨x.property.choose,x.property.choose_spec.1⟩
  have hg (x : D) : klein (g x).val = x.val := x.property.choose_spec.2
  have hl (x : D) : sqNorm x.val < 1 := hg x ▸ norm_less (g x).val
  have er (x : D) : (g x).val.val = raw x.val :=
    congrArg Subtype.val (klein_inj ((hg x).trans (klein_ray _ (hl x)).symm))
  have cg : Continuous g := by
    refine IsEmbedding.subtypeVal.continuous_iff.mpr (IsEmbedding.subtypeVal.continuous_iff.mpr ?_)
    change Continuous (fun x : D => (g x).val.val)
    simp_rw [er]
    exact continuous_iff_continuousAt.mpr fun x =>
      (raw_cont (hl x)).comp continuous_subtype_val.continuousAt
  rw [continuousOn_iff_continuous_restrict]
  have he : D.restrict (extension f) = fun x => klein (f (g x)).val := by
    funext x
    exact (congrArg (extension f) (hg x).symm).trans (finite_value f (g x))
  rw [he]
  exact klein_cont.comp (continuous_subtype_val.comp (hf.comp cg))

theorem delta_klein (x : H) : delta (klein x) = (x.val 0)⁻¹ := by
  rw [delta,norm_klein,sub_sub_cancel,one_div,← inv_pow,sqrt_sq (inv_pos.mpr x.property.2).le]

theorem displacement (f : wallRegion n → wallRegion n)
    {C : ℝ} (hc : 1 ≤ C) (h : ∀ p, -lorentz p.val.val (f p).val.val ≤ C) (x : Space) :
    dist (extension f x) x ^ 2 ≤ 2*(C-1)*delta x := by
  by_cases hx : x ∈ klein '' wallRegion n
  · obtain ⟨p,hp,rfl⟩ := hx
    let u : wallRegion n := ⟨p,hp⟩
    change dist (extension f (klein u.val)) (klein u.val) ^ 2 ≤ _
    rw [finite_value,dist_comm,delta_klein,← div_eq_mul_inv,le_div_iff₀ u.val.property.2]
    have hh := klein_lower hyp_distance u.val (f u).val
    rw [(hyp_distance _ _).2] at hh
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right u.val.property.2.le
      (ht_one (f u).val)) (sq_nonneg _)).trans (hh.trans (by linarith only [h u]))
  rw [extension,dif_neg hx,dist_self,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hc)) (sqrt_nonneg _)

theorem extension_cont (f : wallRegion n → wallRegion n) (hf : Continuous f)
    {C : ℝ} (hc : 1 ≤ C) (h : ∀ p, -lorentz p.val.val (f p).val.val ≤ C) :
    ContinuousOn (extension f) (K n) := by
  intro x hx
  by_cases hs : sqNorm x < 1
  · apply (extension_on f hf x (image_mem hx hs)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, ((sq_cont.tendsto x).eventually
      (gt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds] with z hz hz'
    exact image_mem hz hz'
  have hz : delta x = 0 := sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (not_lt.mp hs))
  have he : x ∉ klein '' wallRegion n := by rintro ⟨p,_,rfl⟩;exact hs (norm_less p)
  apply ContinuousAt.continuousWithinAt
  change Tendsto _ _ (𝓝 (extension f x))
  rw [show extension f x = x by rw [extension,dif_neg he]]
  have ht : Tendsto (fun z => √(2*(C-1)*delta z)) (𝓝 x) (𝓝 0) := by
    simpa [hz] using ((continuous_const (y := 2*(C-1))).mul delta_cont).sqrt.tendsto x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun z => √(2*(C-1)*delta z) + dist z x) (fun _ => dist_nonneg)
    (fun z => (dist_triangle (extension f z) z x).trans (add_le_add_left ?_ _)) ?_
  · exact Real.le_sqrt_of_sq_le (displacement f hc h z)
  · simpa only [zero_add] using ht.add (tendsto_iff_dist_tendsto_zero.mp (show Tendsto (fun z : Space => z) (𝓝 x) (𝓝 x) from tendsto_id))

end CFMPA.Chamber
