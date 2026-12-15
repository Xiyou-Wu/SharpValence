import Lean_Code.Proofs.Cover.Moves

/-! Transport of the barycentric boundary along an injection of the
vertex type. Added ambient coordinates are identically zero. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}
variable {W : Type} (f : V ↪ W)

theorem outer_reflect {a b c : V} (h : outer (enlarge f D) (f a) (f b) (f c)) :
    outer D a b c := by
  obtain ⟨⟨ab,ac,bc,_⟩,s,⟨hs,hc,hm⟩,uniq⟩ := h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
  have hh := (contains_embed f t a b).mp hc
  have hw := (mem_range_embed f).mp hm
  refine ⟨⟨fun h => ab (congrArg _ h),fun h => ac (congrArg _ h),
    fun h => bc (congrArg _ h),_,ht,hh,hw⟩,_,⟨ht,hh,hw⟩,?_⟩
  rintro u ⟨hu,hc',hm'⟩
  have he := uniq _ ⟨in_enlarge f hu,(contains_embed f u _ _).mpr hc',(mem_range_embed f).mpr hm'⟩
  exact funext fun i => f.injective (congrFun he i)

theorem outside_enlarge : outside (enlarge f D) = (Set.image f) '' outside D := by
  ext t
  constructor
  · rintro ⟨x,y,z,h,rfl⟩
    obtain ⟨s,hs,⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,⟨k,rfl⟩⟩ := h.1.2.2.2
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨_,⟨_,_,_,outer_reflect f h,rfl⟩,by simp [Set.image_insert_eq]⟩
  rintro ⟨_,⟨a,b,c,h,rfl⟩,rfl⟩
  exact ⟨_,_,_,outer_embed f h,by simp [Set.image_insert_eq]⟩

variable [Fintype V] [Fintype W]

def pad (x : V → ℝ) : W → ℝ := fun w => ∑ i, if f i = w then x i else 0

omit [Fintype W] in
@[simp] theorem padded (x : V → ℝ) (i : V) : pad f x (f i) = x i := by
  simp [pad,f.injective.eq_iff]

omit [Fintype W] in
theorem pad_zero (x : V → ℝ) {j : W} (hj : j ∉ range f) : pad f x j = 0 :=
  Finset.sum_eq_zero (fun i _ => if_neg (fun e => hj ⟨i,e⟩))

theorem pad_mem {x : V → ℝ} (hx : x ∈ body (outside D)) :
    pad f x ∈ body (outside (enlarge f D)) := by
  obtain ⟨hn,hs,t,ht,hx⟩ := hx
  rw [outside_enlarge]
  refine ⟨fun j => ?_,?_,_,⟨t,ht,rfl⟩,fun j hj => ?_⟩
  · exact Finset.sum_nonneg fun i _ => by split <;> simp [hn]
  · unfold pad
    rw [Finset.sum_comm]
    simpa using hs
  obtain ⟨i,rfl⟩ := (show j ∈ range f from by_contra fun h => hj (pad_zero f _ h))
  exact ⟨i,hx i (by rwa [padded] at hj),rfl⟩

theorem unpad {y : W → ℝ} (hy : y ∈ body (outside (enlarge f D))) :
    (y ∘ f) ∈ body (outside D) ∧ pad f (y ∘ f) = y := by
  rw [outside_enlarge] at hy
  obtain ⟨hn,hs,_,⟨t,ht,rfl⟩,s⟩ := hy
  refine ⟨⟨fun i => hn _,?_,_,ht,fun i hi => ?_⟩,?_⟩
  · simp only [Function.comp_apply]
    rw [← Finset.sum_image f.injective.injOn,← hs]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    by_contra ne
    obtain ⟨i,_,rfl⟩ := s j ne
    exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · obtain ⟨j,hj,he⟩ := s (f i) hi
    exact f.injective he ▸ hj
  funext j
  by_cases hm : j ∈ range f
  · obtain ⟨i,rfl⟩ := hm;exact padded _ _ _
  rw [pad_zero f _ hm]
  exact (by_contra fun he => hm (image_subset_range _ _ (s _ he))).symm

def reindex : ↥(body (outside D)) ≃ₜ ↥(body (outside (enlarge f D))) where
  toFun x := ⟨_,pad_mem f x.property⟩
  invFun y := ⟨_,(unpad f y.property).1⟩
  left_inv x := Subtype.ext (funext fun i => padded _ _ _)
  right_inv y := Subtype.ext (unpad f y.property).2
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    refine continuous_finset_sum _ (fun i _ => ?_)
    split_ifs
    · exact (continuous_apply i).comp continuous_subtype_val
    exact continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (f i)).comp continuous_subtype_val

theorem reindex_vertex (x : ↥(body (outside D))) (i : V) (hx : x.val = Pi.single i 1) :
    (reindex f x).val = Pi.single (f i) 1 := by
  change pad f x.val = _
  rw [hx]
  funext j
  by_cases h : j ∈ range f
  · obtain ⟨k,rfl⟩ := h
    simp [Pi.single_apply,f.injective.eq_iff]
  rw [pad_zero f _ h,Pi.single_eq_of_ne (fun he => h ⟨i,he.symm⟩)]

end CFMPA.Cover.Stellar
