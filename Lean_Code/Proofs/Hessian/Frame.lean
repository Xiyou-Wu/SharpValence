import Lean_Code.Proofs.Local.WallIso
import Lean_Code.Proofs.Descent.Connected
import Lean_Code.Foundations.Geometry.FaceFrame

/-! Local Gram equalities on the (closed) piece determine one ambient frame.
Each neighbourhood spans, including at a corner. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Descent.PathMetric

private theorem target_span {J : Type} {u v : J → V4}
    (hu : Submodule.span ℝ (range u) = ⊤)
    (h : ∀ i j, lorentz (v i) (v j) = lorentz (u i) (u j)) :
    Submodule.span ℝ (range v) = ⊤ := by
  let S := Submodule.span ℝ (range v)
  have ex (x : V4) : ∃ y ∈ S, ∀ i, lorentz y (v i) = lorentz x (u i) := by
    have hx : x ∈ Submodule.span ℝ (range u) := by rw [hu]; trivial
    induction hx using Submodule.span_induction with
    | mem w hw => obtain ⟨i,rfl⟩ := hw; exact ⟨v i,Submodule.subset_span ⟨i,rfl⟩,h i⟩
    | zero => exact ⟨0,S.zero_mem,fun _ => by simp [lorentz]⟩
    | add z w _ _ hz hw =>
      obtain ⟨x,hx,hx'⟩ := hz
      obtain ⟨y,hy,hy'⟩ := hw
      exact ⟨x+y,S.add_mem hx hy,fun i => by rw [lorentz_add,lorentz_add,hx',hy']⟩
    | smul a z _ hz =>
      obtain ⟨y,hy,hy'⟩ := hz
      exact ⟨a • y,S.smul_mem a hy,fun i => by rw [lorentz_scale,lorentz_scale,hy']⟩
  let b := Pi.basisFun ℝ Idx
  choose f hf hg using fun i => ex (b i)
  let L : V4 →ₗ[ℝ] V4 := b.constr ℝ f
  have HL (x : V4) : L x ∈ S ∧ ∀ i, lorentz (L x) (v i) = lorentz x (u i) := by
    have hx : x ∈ Submodule.span ℝ (range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      rw [show L (b i) = f i from b.constr_basis ℝ f i]
      exact ⟨hf i,hg i⟩
    | zero => simp [lorentz]
    | add z w _ _ hz hw =>
      rw [map_add]
      exact ⟨S.add_mem hz.1 hw.1,fun i => by rw [lorentz_add,lorentz_add,hz.2,hw.2]⟩
    | smul a z _ hz =>
      rw [map_smul]
      exact ⟨S.smul_mem _ hz.1,fun i => by rw [lorentz_scale,lorentz_scale,hz.2]⟩
  have hinj : Function.Injective L := fun x y he => test_ext hu fun i => by
    rw [← (HL x).2 i,← (HL y).2 i,he]
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := LinearMap.surjective_of_injective hinj z
  exact (HL x).1

variable {A : Realization.Gram}

theorem piece_nhds_span {x : Piece A} {U : Set (Piece A)} (hu : U ∈ 𝓝 x) :
    Submodule.span ℝ (range (fun y : U => Realization.normalize A y.val.val)) = ⊤ := by
  apply scale_span (v := fun y : U => y.val.val)
    (t := fun y : U => (Real.sqrt (-form A y.val.val y.val.val))⁻¹) _ (fun y =>
      inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (timelike y.val.property))))
  let S := Submodule.span ℝ (range (fun y : U => y.val.val))
  have mem (y : Piece A) (hy : y ∈ U) : y.val ∈ S :=
    Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩
  have allmem (y : Piece A) : y.val ∈ S := by
    rw [nhds_subtype_eq_comap] at hu
    obtain ⟨W,hw,hw'⟩ := mem_comap.mp hu
    let l (t : ℝ) := (1-t) • x.val + t • y.val
    have hc : Continuous l := by unfold l; fun_prop
    have h0 : l 0 = x.val := by simp [l]
    have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), l t ∈ W :=
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (h0.symm ▸ hw)
    obtain ⟨t,ht,ht'⟩ := (hn.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 from
      Ioc_mem_nhdsGT zero_lt_one)).exists
    have hq : Block A (l t) :=
      block_convex A x.property y.property (sub_nonneg.mpr ht'.2) ht'.1.le (by ring)
    have hl : (1-t) • x.val + t • y.val ∈ S := mem ⟨l t,hq⟩ (hw' ht)
    have hx : x.val ∈ S := mem x (hw' (show x.val ∈ W from mem_of_mem_nhds hw))
    have hm := S.smul_mem t⁻¹ (S.sub_mem hl (S.smul_mem (1-t) hx))
    rwa [add_sub_cancel_left,inv_smul_smul₀ ht'.1.ne'] at hm
  have rays (i j : Idx) (h : i ≠ j) : Realization.ray A i j ∈ S := by
    have hc : (edge A i j + 1)⁻¹ • Realization.ray A i j ∈ S :=
      allmem ⟨_,(corner_mem A h).1⟩
    have hh := S.smul_mem (edge A i j + 1) hc
    rwa [smul_inv_smul₀ (by linarith [edge_gt_one A h] : edge A i j + 1 ≠ 0)] at hh
  apply top_unique
  rw [← (Pi.basisFun ℝ Idx).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := (by decide : ∀ i : Idx, ∃ j, i ≠ j) i
  have h : edge A i j • Realization.ray A i j - Realization.ray A j i =
      (edge A i j ^ 2 - 1) • Pi.basisFun ℝ Idx i := by
    funext k
    simp only [Pi.basisFun_apply,Pi.single_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Realization.ray,edge_swap A i j]
    split_ifs <;> ring
  have hs := S.sub_mem (S.smul_mem (edge A i j) (rays i j hj)) (rays j i hj.symm)
  rw [h] at hs
  have hh := S.smul_mem (edge A i j ^ 2 - 1)⁻¹ hs
  rwa [inv_smul_smul₀ (by nlinarith [edge_gt_one A hj] : edge A i j ^ 2 - 1 ≠ 0)] at hh

theorem frame_lift {I : Type} {n : I → V4} (ha : Ordinary A) (f : Piece A → wallRegion n)
    (hf : ∀ x : Piece A, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      -lorentz (vec (f y)) (vec (f z)) = distCosh A y.val z.val) :
    ∃ F : Vec →ₗ[ℝ] V4, (∀ x y, lorentz (F x) (F y) = form A x y) ∧
      (∀ x : Piece A, F (Realization.normalize A x.val) = vec (f x)) := by
  let E := Frame.orderedFrame ha (Equiv.refl Idx)
  have he (x y) : lorentz (E x) (E y) = form A x y :=
    Frame.ordered_form ha _ _ _
  have loc (x : Piece A) : ∃ F : Vec →ₗ[ℝ] V4,
      (∀ a b, lorentz (F a) (F b) = form A a b) ∧
      ∀ᶠ y in 𝓝 x, F (Realization.normalize A y.val) = vec (f y) := by
    obtain ⟨U,hu,h⟩ := hf x
    let r (y : U) := Realization.normalize A y.val.val
    let w (y : U) := vec (f y.val)
    have htop : Submodule.span ℝ (range (E.toLinearMap ∘ r)) = ⊤ := by
      rw [range_comp,← Submodule.map_span,show Submodule.span ℝ (range r) = ⊤ from
        piece_nhds_span hu,Submodule.map_top,LinearMap.range_eq_top]
      exact E.surjective
    have hg (i j : U) : lorentz (w i) (w j) =
        lorentz ((E.toLinearMap ∘ r) i) ((E.toLinearMap ∘ r) j) :=
      (neg_inj.mp (h i.val i.property j.val j.property)).trans (he (r i) (r j)).symm
    obtain ⟨B,hB,hB'⟩ := gram_extension htop (target_span htop hg) hg
    refine ⟨B.toLinearMap.comp E.toLinearMap,fun a b => (hB _ _).trans (he _ _),?_⟩
    filter_upwards [hu] with y hy
    exact hB' ⟨y,hy⟩
  choose L hL hL' using loc
  have hc : IsLocallyConstant L := by
    intro s
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [eventually_eventually_nhds.mpr (hL' x)] with y hy
    have eq : L y = L x := by
      apply LinearMap.ext_on (piece_nhds_span ((hL' y).and hy))
      rintro _ ⟨z,rfl⟩
      exact z.property.1.trans z.property.2.symm
    change L y ∈ s
    rwa [eq]
  letI : PreconnectedSpace (Piece A) :=
    isPreconnected_iff_preconnectedSpace.mp (block_convex A).isPreconnected
  refine ⟨L (sample A),hL _,fun x => ?_⟩
  rw [hc.apply_eq_of_preconnectedSpace (sample A) x]
  exact (hL' x).self_of_nhds

end CFMPA.Kojima
