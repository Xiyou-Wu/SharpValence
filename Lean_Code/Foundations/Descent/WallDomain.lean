import Lean_Code.Foundations.Descent.WallRegion
import Lean_Code.Foundations.Descent.AmbientMetric
import Lean_Code.Foundations.Descent.WallSeparation

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Filter Topology
noncomputable section

variable {I : Type} {n : I → V4}

private theorem normalize_future {v : V4} (h : lorentz v v < 0) (p : 0 < v 0) :
    ∃ (x : H) (a : ℝ), 0 < a ∧ x.val = a • v ∧ klein x = direction v := by
  obtain ⟨x,a,_,hx,he⟩ := timelike_lift h
  have hp := x.property.2
  rw [hx,Pi.smul_apply,smul_eq_mul] at hp
  exact ⟨x,a,pos_of_mul_pos_left hp p.le,hx,he⟩

private theorem combination {x y : H} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    ∃ z : H, klein z = a • klein x+b • klein y ∧
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ (0 < a → 0 < s) ∧ (0 < b → 0 < t) ∧
      ∀ v, lorentz z.val v = s*lorentz x.val v + t*lorentz y.val v := by
  let c := a/x.val 0
  let d := b/y.val 0
  let v := c • x.val+d • y.val
  have hx := x.property.2
  have hy := y.property.2
  have hc : 0 ≤ c := div_nonneg ha hx.le
  have hd : 0 ≤ d := div_nonneg hb hy.le
  have ht : v 0 = 1 := by
    simp only [v,c,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hx.ne',
      div_mul_cancel₀ _ hy.ne',he]
  have pos : 0 < c+d := by
    rcases ha.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos hc (div_pos (by linarith) hy)
    · exact add_pos_of_pos_of_nonneg (div_pos h hx) hd
  have hv : lorentz v v < 0 := by
    unfold v
    rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val (_+_),lorentz_swap y.val (_+_),
      lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_scale,lorentz_scale,
      lorentz_swap y.val x.val,x.property.1,y.property.1]
    have hn := product_one x y
    nlinarith [mul_le_mul_of_nonneg_left hn (mul_nonneg hc hd),sq_pos_of_pos pos]
  obtain ⟨z,k,hk,hz,hk'⟩ := normalize_future hv (by rw [ht];norm_num)
  refine ⟨z,?_,k*c,k*d,by positivity,by positivity,fun h => mul_pos hk (div_pos h hx),
    fun h => mul_pos hk (div_pos h hy),?_⟩
  · rw [hk']
    funext i
    rw [direction,ht,div_one]
    simp only [v,c,d,klein,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro w
    rw [hz,lorentz_scale]
    unfold v
    rw [lorentz_add,lorentz_scale,lorentz_scale]
    ring

theorem wall_convex (n : I → V4) : Convex ℝ (klein '' wallRegion n) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
  obtain ⟨z,hz,s,t,hs,ht,_,_,hw⟩ := combination (x := x) (y := y) ha hb he
  refine ⟨z,?_,hz⟩
  intro i
  rw [hw]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (hx i))
    (mul_nonpos_of_nonneg_of_nonpos ht (hy i))


theorem wall_not_int {x : H} {i : I} (hn : lorentz (n i) (n i) = 1)
    (hx : x ∈ plane (n i)) : x ∉ interior (wallRegion n) := by
  intro hi
  change lorentz x.val (n i) = 0 at hx
  let v (t : ℝ) := x.val+t • n i
  have v0 : v 0 = x.val := by simp [v]
  let w (t : ℝ) := normalize (v t)
  have w0 : w 0 = x.val := by simp [w,normalize,v0,x.property.1]
  have hc : Continuous v := by unfold v;fun_prop
  have lc : Continuous (fun t => lorentz (v t) (v t)) := by unfold lorentz;fun_prop
  have hw : ContinuousAt w 0 := by
    have ne : Real.sqrt (-lorentz (v 0) (v 0)) ≠ 0 := by simp [v0,x.property.1]
    exact ((lc.continuousAt.neg.sqrt).inv₀ ne).smul hc.continuousAt
  obtain ⟨U,hU,hxU⟩ := isOpen_induced_iff.mp
    (show IsOpen (interior (wallRegion n)) from isOpen_interior)
  have h0 : w 0 ∈ U := by
    rw [w0]
    rw [← hxU] at hi
    exact hi
  have h1 := hw.eventually (hU.eventually_mem h0)
  have h2 := (lc.tendsto 0).eventually (eventually_lt_nhds
    (show lorentz (v 0) (v 0) < 0 by rw [v0,x.property.1];norm_num))
  have h3 := ((continuous_apply 0).comp hc).tendsto 0
  have h4 := h3.eventually (eventually_gt_nhds (show 0 < v 0 0 by rw [v0];exact x.property.2))
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), w t ∈ U ∧ lorentz (v t) (v t) < 0 ∧ 0 < v t 0 :=
    (h1.and (h2.and h4)).filter_mono nhdsWithin_le_nhds
  have hpos' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,hv,hp⟩ := (hpos'.and hh).exists
  have hpos := Real.sqrt_pos.mpr (neg_pos.mpr hv)
  have hu' : lorentz (w t) (w t) = -1 := by
    unfold w normalize
    rw [lorentz_scale,lorentz_swap _ (_ • _),lorentz_scale,← mul_assoc,← pow_two,
      inv_pow,Real.sq_sqrt (neg_nonneg.mpr hv.le)]
    field_simp [hv.ne]
  let y : H := ⟨w t,hu',mul_pos (inv_pos.mpr hpos) hp⟩
  have hy : y ∈ interior (wallRegion n) := by rw [← hxU]; exact hu
  have hle : lorentz (w t) (n i) ≤ 0 := interior_subset hy i
  unfold w normalize at hle
  rw [lorentz_scale] at hle
  have hm := nonpos_of_mul_nonpos_right hle (inv_pos.mpr hpos)
  unfold v at hm
  rw [lorentz_add,lorentz_scale,hx,hn] at hm
  linarith

theorem wall_domain (hn : ∀ i, lorentz (n i) (n i) = 1)
    (dis : Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j))))
    (inc : ∀ i, plane (n i) ⊆ wallRegion n) {i j : I} (ne : i ≠ j) :
    Domain (wallRegion n) := by
  have sep (a b : I) (h : a ≠ b) : lorentz (n a) (n b) ≤ -1 :=
    separated_normals (hn a) (hn b) (dis h) (fun _ hx => inc a hx b) (fun _ hx => inc b hx a)
  have bd (a : I) : plane (n a) ⊆ frontier (wallRegion n) :=
    fun x hx => ⟨subset_closure (inc a hx),wall_not_int (hn a) hx⟩
  refine ⟨wall_closed n,wall_convex n,?_,(plane_point (hn i)).mono (bd i),I,n,hn,?_,dis⟩
  · obtain ⟨x,hx⟩ := plane_point (hn i)
    obtain ⟨y,hy⟩ := plane_point (hn j)
    obtain ⟨z,_,s,t,hs,ht,hs',ht',hw⟩ := combination (x := x) (y := y) (a := 1/2)
      (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨z,wall_interior hn sep ?_⟩
    intro k
    rw [hw]
    by_cases h : k = i
    · subst k
      have ny := (inc j hy i).lt_of_ne (fun h => Set.disjoint_left.mp (dis ne) h hy)
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs (inc i hx i))
        (mul_neg_of_pos_of_neg (ht' (by norm_num)) ny)
    · have nx := (inc i hx k).lt_of_ne (fun he => Set.disjoint_left.mp (dis h) he hx)
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (hs' (by norm_num)) nx)
        (mul_nonpos_of_nonneg_of_nonpos ht (inc j hy k))
  · refine Set.Subset.antisymm ?_ (Set.iUnion_subset bd)
    intro x hx
    by_contra h
    apply hx.2
    apply wall_interior hn sep
    intro k
    exact ((wall_closed n).frontier_subset hx k).lt_of_ne
      (fun he => h (Set.mem_iUnion.mpr ⟨k,he⟩))

end
end CFMP7.Descent.Rigidity
