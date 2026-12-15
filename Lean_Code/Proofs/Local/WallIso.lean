import Lean_Code.Proofs.Local.Lift

/-! R2 §12. Wall regions span Minkowski space. Their Lorentz Gram
matrix determines the linear extension of any actual lifted isometry. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
variable {W U : Type} {n : W → V4} {m : U → V4}

abbrev vec {W : Type} {n : W → V4} (x : wallRegion n) := x.val.val

theorem interior_test (hn : WallNormals n) (a : Tile n) (i : W) :
    ∃ x : wallRegion n, lorentz (vec x) (n i) < 0 := by
  obtain ⟨j,hj⟩ : ∃ j : W, j ≠ i := by
    by_cases h : a.label 0 = i
    · exact ⟨a.label 1,h ▸ a.inj.ne (by decide : (1:Idx) ≠ 0)⟩
    exact ⟨_,h⟩
  obtain ⟨x,hx⟩ := plane_point (hn.1 j)
  have he := hn.boundary.2 j hx
  exact ⟨⟨x,he⟩,(he i).lt_of_ne (fun h => Set.disjoint_left.mp (hn.boundary.1 hj) hx h)⟩

theorem span_region (hn : WallNormals n) (a : Tile n) (ha : Ordinary a.A) :
    Submodule.span ℝ (Set.range (vec (n := n))) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (vec (n := n)))
  have mem (x : wallRegion n) : vec x ∈ S := Submodule.subset_span ⟨_,rfl⟩
  have col (i) : n i ∈ S := by
    obtain ⟨x,hx⟩ := interior_test hn a i
    obtain ⟨R,γ,hR,_,hreg,hray,hend⟩ := ray x.property hn i
    let r : Icc (0:ℝ) R := ⟨R,hR,le_rfl⟩
    obtain ⟨c,hc,he⟩ := hray r
    have H := hend r rfl
    rw [he,lorentz_scale,lorentz_add,lorentz_scale,hn.1,mul_one] at H
    have hr : r.val ≠ 0 := by
      intro e
      rw [e,add_zero] at H
      exact (mul_neg_of_pos_of_neg hc hx).ne H
    have h : (γ r).val ∈ S := mem ⟨_,hreg r⟩
    rw [he] at h
    have h' := S.smul_mem c⁻¹ h
    rw [inv_smul_smul₀ hc.ne'] at h'
    have h'' := S.smul_mem r.val⁻¹ (S.sub_mem h' (mem x))
    rwa [vec,add_sub_cancel_left,inv_smul_smul₀ hr] at h''
  apply top_unique
  intro z _
  change z ∈ S
  rw [a.coord_expansion ha z]
  exact S.sum_mem (fun i _ => S.smul_mem _ (col _))

theorem radial_extension (hn : WallNormals n) (hm : WallNormals m)
    (a : Tile n) (b : Tile m) (ha : Ordinary a.A) (hb : Ordinary b.A)
    (g : wallRegion n ≃ₜ wallRegion m)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, lorentz (vec (g x)) (vec (g y)) = lorentz (vec x) (vec y)) :
    ∃ L : V4 ≃ₗ[ℝ] V4, (∀ x y, lorentz (L x) (L y) = lorentz x y) ∧
      ∀ x, L (vec x) = vec (g x) := by
  have he (x) : ∀ᶠ y in 𝓝 x, hypDist (g x).val (g y).val = hypDist x.val y.val := by
    filter_upwards [h x] with y hy
    exact congrArg Hyperbolic.invCosh (congrArg Neg.neg hy)
  have hf (x) : ∀ᶠ y in 𝓝 x, hypDist (g.symm x).val (g.symm y).val = hypDist x.val y.val := by
    filter_upwards [(g.symm.continuous.tendsto x).eventually (he (g.symm x))] with y hy
    simpa using hy.symm
  have hg (x y) : hypDist (g x).val (g y).val = hypDist x.val y.val :=
    le_antisymm (distance_le g he x y) (by simpa using distance_le g.symm hf (g x) (g y))
  have top : Submodule.span ℝ (Set.range (fun x => vec (g x))) = ⊤ := by
    change Submodule.span ℝ (Set.range (vec ∘ g)) = ⊤
    rw [Set.range_comp,g.surjective.range_eq,Set.image_univ]
    exact span_region hm b hb
  apply gram_extension (span_region hn a ha) top
  intro i j
  have eq := (hyp_distance (g i).val (g j).val).2
  rw [hg,(hyp_distance _ _).2] at eq
  exact (neg_inj.mp eq).symm

theorem wall_characterization (hn : WallNormals n) (a : Tile n)
    (v : V4) (hv : lorentz v v = 1) (hout : ∀ x : wallRegion n, lorentz (vec x) v ≤ 0)
    (x : wallRegion n) (hx : lorentz (vec x) v = 0) : v ∈ Set.range n := by
  have hf : x.val ∈ frontier (wallRegion n) := by
    refine ⟨subset_closure x.property,fun hi => ?_⟩
    let p : Unit → V4 := fun _ => v
    exact wall_not_int (n := p) (i := ()) hv hx
      (interior_mono (show wallRegion n ⊆ wallRegion p from fun z hz _ => hout ⟨z,hz⟩) hi)
  rw [hn.frontier] at hf
  obtain ⟨i,hi⟩ := mem_iUnion.mp hf
  let c := lorentz v (n i)
  let u := v + (-c) • n i
  have hi' : lorentz (vec x) (n i) = 0 := hi
  have hu : lorentz u (n i) = 0 := by
    rw [show u = v + (-c) • n i from rfl,lorentz_add,lorentz_scale,hn.1]
    unfold c
    ring
  have Hzero (t : ℝ) : lorentz (vec x + t • u) (n i) = 0 := by
    rw [lorentz_add,lorentz_scale,hi',hu]; ring
  have hu' : lorentz u v ≤ 0 := by
    let z (t : ℝ) := vec x + t • u
    have hc : Continuous z := by unfold z; fun_prop
    have hq : Continuous (fun t => lorentz (z t) (z t)) := by unfold lorentz; fun_prop
    have ht : Continuous (fun t => z t 0) := (continuous_apply _).comp hc
    have hz : z 0 = vec x := by simp [z]
    have h₁ := (hq.tendsto 0).eventually (eventually_lt_nhds
      (show lorentz (z 0) (z 0) < 0 by rw [hz,x.val.property.1];norm_num))
    have h₂ := (ht.tendsto 0).eventually (eventually_gt_nhds
      (show 0 < z 0 0 by rw [hz]; exact x.val.property.2))
    obtain ⟨t,ht,ht₁,ht₂⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
      self_mem_nhdsWithin).and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
    let s := (Real.sqrt (-lorentz (z t) (z t)))⁻¹
    have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr ht₁))
    have unit : lorentz (s • z t) (s • z t) = -1 := by
      rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two]
      unfold s
      rw [inv_pow,Real.sq_sqrt (neg_nonneg.mpr ht₁.le)]
      field_simp [ht₁.ne]
    let y : H := ⟨_,unit,mul_pos hs ht₂⟩
    have hy : y ∈ plane (n i) := by
      change lorentz (s • z t) _ = 0
      rw [lorentz_scale,Hzero,mul_zero]
    have hh := hout ⟨y,hn.boundary.2 _ hy⟩
    change lorentz (s • (vec x + t • u)) v ≤ 0 at hh
    rw [lorentz_scale,lorentz_add,lorentz_scale,hx,zero_add] at hh
    exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hh hs) ht
  have he : u = 0 := by
    have per : lorentz u x.val.val = 0 := by
      unfold u
      rw [lorentz_add,lorentz_scale,lorentz_swap v _,lorentz_swap (n i) _,hx,hi']
      ring
    obtain ⟨hl,hh⟩ := tangent_positive x.val u per
    apply hh
    apply le_antisymm _ hl
    conv_lhs => arg 2; unfold u
    rw [lorentz_swap,lorentz_add,lorentz_scale,lorentz_swap v _,lorentz_swap (n i) _,hu,
      mul_zero,add_zero]
    exact hu'
  have e : v = c • n i := by
    simpa [u,neg_smul,← sub_eq_add_neg,sub_eq_zero] using he
  have one : c^2 = 1 := by
    rw [e,lorentz_scale,lorentz_swap,lorentz_scale,hn.1,mul_one,← pow_two] at hv
    exact hv
  obtain ⟨z,hz⟩ := interior_test hn a i
  have nonneg : 0 ≤ c := by
    have hh := hout z
    rw [e,lorentz_swap,lorentz_scale,lorentz_swap] at hh
    exact le_of_not_gt fun h => hh.not_gt (mul_pos_of_neg_of_neg h hz)
  have hc : c = 1 := by nlinarith
  exact ⟨i,by rw [e,hc,one_smul]⟩

end CFMPA.Kojima
