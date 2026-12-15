import Lean_Code.Proofs.Sharp.Model

/-! R2 Lemma 7.2. The nontrivial faces of a compact affine polygon are
segments. The relative interior of such a face meets no other supporting line. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Set

theorem Form.mix_eval (l : Form) (x y : XY) {a b : ℝ} (h : a+b=1) :
    l (a • x + b • y) = a * l x + b * l y := by
  simp only [Form.eval, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination -l.c * h

theorem poly_convex {I : Type} (L : I → Form) : Convex ℝ (poly L) := by
  intro x hx y hy a b ha hb h i
  rw [Form.mix_eval _ _ _ h]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy i))

variable {I : Type} (L : I → Form) (o : XY) (ho : ∀ i, L i o < 0)
  (hc : IsCompact (poly L))
  (hne : ∀ i j, i ≠ j → ∀ x ∈ side L i, ∀ y ∈ side L i, x ≠ y →
    x ∈ side L j → y ∉ side L j)

private theorem projected_segment {s : Set XY} (hs : IsCompact s) (hv : Convex ℝ s)
    (ht : ∃ x ∈ s, ∃ y ∈ s, x ≠ y) (f : XY → ℝ) (hf : Continuous f)
    (hm : ∀ x y : XY, ∀ a b : ℝ, f (a • x + b • y) = a * f x + b * f y)
    (hi : InjOn f s) :
    ∃ x y, x ≠ y ∧ s = segment ℝ x y := by
  obtain ⟨p,hp,q,hq,hpq⟩ := ht
  obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn ⟨p,hp⟩ hf.continuousOn
  obtain ⟨y,hy,hmax⟩ := hs.exists_isMaxOn ⟨p,hp⟩ hf.continuousOn
  have hxy : x ≠ y := by
    rintro rfl
    exact hpq (hi hp hq ((hmax hp).antisymm (hmin hp) |>.trans
      ((hmin hq).antisymm (hmax hq))))
  refine ⟨x,y,hxy,Subset.antisymm ?_ (hv.segment_subset hx hy)⟩
  intro z hz
  have hmem : f z ∈ segment ℝ (f x) (f y) := by
    rw [segment_eq_Icc (show f x ≤ f y from hmin hy)]
    exact ⟨hmin hz,hmax hz⟩
  obtain ⟨a,b,ha,hb,h,he⟩ := hmem
  exact ⟨a,b,ha,hb,h,hi (hv hx hy ha hb h) hz ((hm x y a b).trans he)⟩

include ho hc in
theorem side_segment (i : I) (hi : active L i) :
    ∃ x y, x ≠ y ∧ side L i = segment ℝ x y := by
  have hs : IsCompact (side L i) :=
    hc.inter_right (isClosed_eq (show Continuous (L i).eval by unfold Form.eval; fun_prop)
      continuous_const)
  have hv : Convex ℝ (side L i) := by
    intro x hx y hy a b ha hb h
    exact ⟨poly_convex L hx.1 hy.1 ha hb h, by rw [Form.mix_eval _ _ _ h,hx.2,hy.2];ring⟩
  by_cases hb : (L i).b = 0
  · have ha : (L i).a ≠ 0 := by
      intro hz
      obtain ⟨x,hx,_⟩ := hi
      have hh := ho i
      have hx' := hx.2
      simp only [Form.eval,hz,hb,zero_mul,add_zero,zero_add] at hh hx'
      exact hh.ne hx'
    apply projected_segment hs hv hi Prod.snd continuous_snd (by intros; rfl)
    intro x hx y hy hxy
    refine Prod.ext ?_ hxy
    have H := hx.2.trans hy.2.symm
    simp only [Form.eval,hb,zero_mul,add_zero,add_left_inj] at H
    exact mul_left_cancel₀ ha H
  apply projected_segment hs hv hi Prod.fst continuous_fst (by intros; rfl)
  intro x hx y hy hxy
  refine Prod.ext hxy ?_
  have H := hx.2.trans hy.2.symm
  simp only [Form.eval,hxy,add_left_inj,add_right_inj] at H
  exact mul_left_cancel₀ hb H

include hne in
theorem side_endpoint {i j : I} (hji : j ≠ i) {x y : XY} (hxy : x ≠ y)
    (he : side L i = segment ℝ x y) (z : XY) (hz : z ∈ side L i) (hj : z ∈ side L j) :
    z = x ∨ z = y := by
  by_contra! h
  have hx : x ∈ side L i := he.symm ▸ left_mem_segment ℝ x y
  have hy : y ∈ side L i := he.symm ▸ right_mem_segment ℝ x y
  rw [he] at hz
  obtain ⟨a,b,ha,hb,h1,rfl⟩ := mem_openSegment_of_ne_left_right h.1.symm h.2.symm hz
  have H := hj.2
  rw [Form.mix_eval _ _ _ h1] at H
  have hu := mul_nonpos_of_nonneg_of_nonpos ha.le (hx.1 j)
  have hv := mul_nonpos_of_nonneg_of_nonpos hb.le (hy.1 j)
  exact hne i j hji.symm x hx y hy hxy
    ⟨hx.1,(mul_eq_zero.mp (show a * L j x = 0 by linarith)).resolve_left ha.ne'⟩
    ⟨hy.1,(mul_eq_zero.mp (show b * L j y = 0 by linarith)).resolve_left hb.ne'⟩

end CFMPA.Dir
