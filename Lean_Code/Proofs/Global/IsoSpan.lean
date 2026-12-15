import Lean_Code.Foundations.Descent.IdealSpan
import Lean_Code.Foundations.Descent.AmbientMetric

/-! R2 §3. Every nonempty ambient open set spans the Lorentz space.
The span remains full under any map preserving all hyperbolic distances
on the set, without an openness assumption on the image. -/
noncomputable section
namespace CFMPA.Development
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set

/-- Adapted from CFMPA.Descent.Marking.Chamber.span_inside. -/
theorem span_inside {K : Set H} (hi : (interior K).Nonempty) :
    Submodule.span ℝ (Set.range (fun x : K => x.val.val)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (fun x : K => x.val.val))
  have hm (x : H) (hx : x ∈ K) : x.val ∈ S := Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨x,hx⟩ := hi
  obtain ⟨U,hu,h⟩ := isOpen_induced_iff.mp (isOpen_interior (s := K))
  have hU : x.val ∈ U := by change x ∈ Subtype.val ⁻¹' U; rwa [h]
  apply top_unique
  intro z _
  let v (t : ℝ) := x.val + t • z
  have hv : Continuous v := by unfold v; fun_prop
  have hq : Continuous (fun t => -lorentz (v t) (v t)) := by unfold lorentz; fun_prop
  have h0 : v 0 = x.val := by simp [v]
  let r (t) := (Real.sqrt (-lorentz (v t) (v t)))⁻¹
  have hq0 : -lorentz (v 0) (v 0) = 1 := by rw [h0,x.property.1,neg_neg]
  have hr : ContinuousAt r 0 := hq.sqrt.continuousAt.inv₀ (by simp [hq0])
  have he : r 0 • v 0 = x.val := by simp [r,h0,x.property.1]
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), r t • v t ∈ U :=
    (hr.smul hv.continuousAt).eventually (hu.mem_nhds (by change r 0 • v 0 ∈ U; rw [he]; exact hU))
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), 0 < v t 0 :=
    ((continuous_apply _).comp hv).continuousAt.eventually (eventually_gt_nhds
      (by rw [Function.comp_apply,h0]; exact x.property.2))
  have hp := (hq.tendsto 0).eventually (eventually_gt_nhds (by rw [hq0]; exact zero_lt_one))
  obtain ⟨t,tpos,ht',ht0,hpos⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and ((hh.and (ht.and hp)).filter_mono nhdsWithin_le_nhds)).exists
  have hrt : 0 < r t := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hunit : lorentz (r t • v t) (r t • v t) = -1 := by
    rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two]
    unfold r
    rw [inv_pow,Real.sq_sqrt hpos.le]
    field_simp [(neg_pos.mp hpos).ne]
  let y : H := ⟨_,hunit,mul_pos hrt ht0⟩
  have hy : y ∈ interior K := by rw [← h]; exact ht'
  have hy' : r t • v t ∈ S := hm y (interior_subset hy)
  have hv' := S.smul_mem (r t)⁻¹ hy'
  rw [inv_smul_smul₀ hrt.ne'] at hv'
  have hz := S.smul_mem t⁻¹ (S.sub_mem hv' (hm x (interior_subset hx)))
  rwa [show v t = x.val + t • z from rfl,add_sub_cancel_left,inv_smul_smul₀ tpos.ne'] at hz

variable {J : Type} {u : J → V4} {v : J → H}

theorem image_span (hv : Nonempty J) (hu : Submodule.span ℝ (range u) = ⊤)
    (h : ∀ i j, lorentz (v i).val (v j).val = lorentz (u i) (u j)) :
    Submodule.span ℝ (range (fun i => (v i).val)) = ⊤ := by
  let S := Submodule.span ℝ (range (fun i => (v i).val))
  have inS (i : J) : (v i).val ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have ortho (z : V4) (hz : z ∈ S) (ho : ∀ i, lorentz z (v i).val = 0) : z = 0 := by
    have hh (w : V4) (hw : w ∈ S) : lorentz w z = 0 := by
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨i,rfl⟩ := hw; exact (lorentz_swap _ _).trans (ho i)
      | zero => simp [lorentz]
      | add x y _ _ hx hy => rw [lorentz_add,hx,hy,add_zero]
      | smul a x _ hx => rw [lorentz_scale,hx,mul_zero]
    obtain ⟨i⟩ := hv
    exact (tangent_positive (v i) z (ho i)).2 (hh z hz)
  have ext (x y : V4) (hx : x ∈ S) (hy : y ∈ S)
      (he : ∀ i, lorentz x (v i).val = lorentz y (v i).val) : x = y := by
    apply sub_eq_zero.mp
    apply ortho _ (S.sub_mem hx hy)
    intro i
    rw [sub_eq_add_neg,← neg_one_smul ℝ y,lorentz_add,lorentz_scale,he]
    ring
  have ex (x : V4) : ∃ y ∈ S, ∀ i, lorentz y (v i).val = lorentz x (u i) := by
    have hx : x ∈ Submodule.span ℝ (range u) := by rw [hu]; trivial
    induction hx using Submodule.span_induction with
    | mem w hw => obtain ⟨i,rfl⟩ := hw; exact ⟨_,inS i,h i⟩
    | zero => exact ⟨0,S.zero_mem,fun _ => by simp [lorentz]⟩
    | add z w _ _ hz hw =>
      obtain ⟨x,hx,hx'⟩ := hz
      obtain ⟨y,hy,hy'⟩ := hw
      exact ⟨x+y,S.add_mem hx hy,fun i => by rw [lorentz_add,lorentz_add,hx',hy']⟩
    | smul a z _ hz =>
      obtain ⟨y,hy,hy'⟩ := hz
      exact ⟨a • y,S.smul_mem a hy,fun i => by rw [lorentz_scale,lorentz_scale,hy']⟩
  choose f hf he using ex
  let L : V4 →ₗ[ℝ] V4 := {
    toFun := f
    map_add' := fun x y => ext _ _ (hf _) (S.add_mem (hf _) (hf _))
      (fun i => by rw [he,lorentz_add,lorentz_add,he,he])
    map_smul' := fun a x => ext _ _ (hf _) (S.smul_mem _ (hf _))
      (fun i => by rw [he,lorentz_scale,lorentz_scale,he]; rfl) }
  have inj : Function.Injective L := by
    intro x y heq
    change f x = f y at heq
    exact test_ext hu fun i => by rw [← he,← he y,heq]
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective inj x
  exact hf y

theorem extend_subset (S : Set H) (hi : (interior S).Nonempty) (φ : H → H)
    (h : ∀ x ∈ S, ∀ y ∈ S, hypDist (φ x) (φ y) = hypDist x y) :
    ∃ G : V4 ≃ₗ[ℝ] V4, (∀ x y, lorentz (G x) (G y) = lorentz x y) ∧
      ∀ x ∈ S, G x.val = (φ x).val := by
  have hs := span_inside hi
  have he (x y : S) : lorentz (φ x).val (φ y).val = lorentz x.val.val y.val.val := by
    have H := (hyp_distance (φ x) (φ y)).2
    rw [h _ x.property _ y.property,(hyp_distance _ _).2] at H
    exact (neg_inj.mp H).symm
  have hv := image_span (v := fun x : S => φ x) (Set.nonempty_coe_sort.mpr
    (hi.mono interior_subset)) hs he
  obtain ⟨G,hG,eG⟩ := gram_extension hs hv he
  exact ⟨G,hG,fun x hx => eG ⟨x,hx⟩⟩

end CFMPA.Development
