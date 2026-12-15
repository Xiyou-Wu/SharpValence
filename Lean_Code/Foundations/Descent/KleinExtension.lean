import Lean_Code.Foundations.Descent.KleinUniform
import Lean_Code.Foundations.Descent.IdealCircle

/-! R1 §7. A controlled map of a Klein-convex set extends to the ideal
set and respects every specified peripheral circle. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Topology Filter
noncomputable section

def LipschitzBounds (d : H → H → ℝ) (K : Set H) (f : H → H) (L : ℝ) :=
  ∀ x ∈ K, ∀ y ∈ K, d x y ≤ L*d (f x) (f y) ∧ d (f x) (f y) ≤ L*d x y

def ExtendsTo (K : Set H) (f : H → H) (g : ideal K → ideal K) : Prop :=
  ∀ (u : ideal K) (z : ℕ → H), (∀ i, z i ∈ K) →
    Tendsto (klein ∘ z) atTop (𝓝 u.val) →
    Tendsto (klein ∘ f ∘ z) atTop (𝓝 (g u).val)

variable {d : H → H → ℝ} {K : Set H} {f : H → H} {L : ℝ}

theorem approx_ideal {u : Space} (hu : u ∈ ideal K) :
    ∃ z : ℕ → H, (∀ i, z i ∈ K) ∧ Tendsto (klein ∘ z) atTop (𝓝 u) := by
  obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp hu.1
  choose z hz he using hs
  rw [show s = klein ∘ z from (funext he).symm] at hl
  exact ⟨z,hz,hl⟩

private theorem tends_ideal (hd : Distance d) (map : Set.MapsTo f K K)
    (hb : LipschitzBounds d K f L)
    {z : ℕ → H} (hz : ∀ i, z i ∈ K) {u v : Space} (hu : u ∈ ideal K)
    (h : Tendsto (klein ∘ z) atTop (𝓝 u))
    (h' : Tendsto (klein ∘ f ∘ z) atTop (𝓝 v)) :
    v ∈ ideal K := by
  have hc : Continuous sqNorm := by unfold sqNorm; fun_prop
  have hv : v ∈ closure (klein '' K) :=
    mem_closure_of_tendsto h' (Eventually.of_forall fun i => ⟨_,map (hz i),rfl⟩)
  have he : sqNorm u = 1 := hu.2
  obtain ⟨N,hN⟩ := exists_nat_gt L
  let a := z 0
  let C := 2*a.val 0*(8*(f a).val 0)^N
  have hi (i) : (1-sqNorm (klein (f (z i))))^N ≤ C^2 * (1-sqNorm (klein (z i))) := by
    have le : d (z i) a ≤ N*d (f (z i)) (f a) :=
      (hb _ (hz i) _ (hz 0)).1.trans (mul_le_mul_of_nonneg_right hN.le (hd _ _).1)
    have hh : (z i).val 0 ≤ C*((f (z i)).val 0)^N := image_growth hd le
    have p := (z i).property.2
    have q := (f (z i)).property.2
    rw [norm_klein,norm_klein,sub_sub_cancel,sub_sub_cancel,div_pow,one_pow]
    field_simp
    rw [mul_comm _ (C^2)]
    simpa [mul_pow,← pow_mul,Nat.mul_comm] using pow_le_pow_left₀ p.le hh 2
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub ((hc.tendsto v).comp h')).pow N
  have h₂ := ((tendsto_const_nhds (x := (1:ℝ))).sub ((hc.tendsto u).comp h)).const_mul (C^2)
  have H := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall hi)
  have hv' : sqNorm v ≤ 1 :=
    le_of_tendsto ((hc.tendsto v).comp h') (Eventually.of_forall fun _ => (norm_less _).le)
  rw [he,sub_self,mul_zero] at H
  refine ⟨hv,show sqNorm v = 1 from hv'.eq_of_not_lt ?_⟩
  intro hlt
  exact H.not_gt (pow_pos (sub_pos.mpr hlt) _)

theorem klein_extension (hd : Distance d) (hk : Convex ℝ (klein '' K))
    (map : Set.MapsTo f K K) (hL : 1 ≤ L) (hb : LipschitzBounds d K f L) :
    ∃ g, ExtendsTo K f g := by
  have ex (u : ideal K) : ∃ v : ideal K, ∀ z : ℕ → H, (∀ i, z i ∈ K) →
      Tendsto (klein ∘ z) atTop (𝓝 u.val) →
      Tendsto (klein ∘ f ∘ z) atTop (𝓝 v.val) := by
    obtain ⟨x,hx,hxl⟩ := approx_ideal u.property
    have hu := klein_uniform hd hk (hx 0) hL hb
    have hc : CauchySeq (klein ∘ f ∘ x) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨δ,hδ,he⟩ := hu ε hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hxl.cauchySeq δ hδ
      exact ⟨N,fun i hi j hj => he _ (hx i) _ (hx j) (hN i hi j hj)⟩
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨v,tends_ideal hd map hb hx u.property hxl hv⟩,?_⟩
    intro z hz hzl
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,he⟩ := hu (ε/2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hxl (δ/2) (half_pos hδ),
      Metric.tendsto_nhds.mp hzl (δ/2) (half_pos hδ),
      Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε)] with i hi hi' hvi
    have H : dist (klein (z i)) (klein (x i)) < δ := by
      simp only [Function.comp_apply] at hi hi'
      linarith [dist_triangle_right (klein (z i)) (klein (x i)) u.val]
    change dist (klein (f (z i))) v < ε
    simp only [Function.comp_apply] at hvi
    exact (dist_triangle _ (klein (f (x i))) _).trans_lt
      (by linarith [he _ (hz i) _ (hx i) H])
  choose g hg using ex
  exact ⟨g,hg⟩

end
end CFMP7.Descent.Rigidity
