import Lean_Code.Proofs.Local.Modulus

/-! R2 §12. Coarse two-domain version of KleinExtension and BoundaryMap
from CFMP7. Limits only use the near-sphere modulus. -/
noncomputable section
namespace CFMPA.Coarse
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity CFMP7.Descent.Rigidity.Visual Real Filter Topology
variable {K T : Set H} {f g : H → H} {N : ℕ}

def Extends (K T : Set H) (f : H → H) (g : ideal K → ideal T) : Prop :=
  ∀ (u : ideal K) (z : ℕ → H), (∀ i, z i ∈ K) →
    Tendsto (klein ∘ z) atTop (𝓝 u.val) →
    Tendsto (klein ∘ f ∘ z) atTop (𝓝 (g u).val)

structure Bridge (K T : Set H) (f g : H → H) (N : ℕ) : Prop where
  src : Convex ℝ (klein '' K)
  dst : Convex ℝ (klein '' T)
  forward : Set.MapsTo f K T
  back : Set.MapsTo g T K
  left : Set.LeftInvOn g f K
  right : Set.LeftInvOn f g T
  pos : 0 < N
  bounds : Bounds K f N

theorem Bridge.symm (h : Bridge K T f g N) : Bridge T K g f N := by
  refine ⟨h.dst,h.src,h.back,h.forward,h.right,h.left,h.pos,?_⟩
  intro x hx y hy
  have H := h.bounds _ (h.back hx) _ (h.back hy)
  rw [h.right hx,h.right hy] at H
  exact H.symm

theorem high {z : ℕ → H} {u : Space} (hu : u ∈ ideal K)
    (h : Tendsto (klein ∘ z) atTop (𝓝 u)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, 1 ≤ δ * (z i).val 0 ^ 2 := by
  have hc : Continuous sqNorm := by unfold sqNorm; fun_prop
  have he : sqNorm u = 1 := hu.2
  filter_upwards [((hc.tendsto u).comp h).eventually
    (eventually_gt_nhds (show 1-δ < sqNorm u by linarith))] with i hi
  change 1-δ < sqNorm (klein (z i)) at hi
  rw [norm_klein] at hi
  exact (div_le_iff₀ (sq_pos_of_pos (z i).property.2)).mp (by linarith)

private theorem tends_ideal (map : Set.MapsTo f K T)
    (hb : Bounds K f N)
    {z : ℕ → H} (hz : ∀ i, z i ∈ K) {u v : Space} (hu : u ∈ ideal K)
    (h : Tendsto (klein ∘ z) atTop (𝓝 u))
    (h' : Tendsto (klein ∘ f ∘ z) atTop (𝓝 v)) :
    v ∈ ideal T := by
  have hc : Continuous sqNorm := by unfold sqNorm; fun_prop
  have hv : v ∈ closure (klein '' T) :=
    mem_closure_of_tendsto h' (Eventually.of_forall fun i => ⟨_,map (hz i),rfl⟩)
  have he : sqNorm u = 1 := hu.2
  let a := z 0
  let C := 2*a.val 0*(8*exp 1*(f a).val 0)^N
  have hi (i) : (1-sqNorm (klein (f (z i))))^N ≤ C^2 * (1-sqNorm (klein (z i))) := by
    have hh : (z i).val 0 ≤ C*((f (z i)).val 0)^N := grow (f := f) (hb _ (hz i) _ (hz 0)).1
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

theorem extension (hn : 0 < N) (hk : Convex ℝ (klein '' K))
    (map : Set.MapsTo f K T) (hb : Bounds K f N) :
    ∃ g, Extends K T f g := by
  have ex (u : ideal K) : ∃ v : ideal T, ∀ z : ℕ → H, (∀ i, z i ∈ K) →
      Tendsto (klein ∘ z) atTop (𝓝 u.val) →
      Tendsto (klein ∘ f ∘ z) atTop (𝓝 v.val) := by
    obtain ⟨x,hx,hxl⟩ := approx_ideal u.property
    have hu := modulus hn ((x 0).val 0) ((f (x 0)).val 0)
    have hc : CauchySeq (klein ∘ f ∘ x) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨δ,hδ,he⟩ := hu ε hε
      obtain ⟨i,hi⟩ := Metric.cauchySeq_iff.mp hxl.cauchySeq δ hδ
      obtain ⟨j,hj⟩ := eventually_atTop.1 (high u.property hxl hδ)
      exact ⟨max i j,fun p hp q hq => he _ _ _ hk (hx 0) rfl rfl hb _ (hx p) _ (hx q)
        (hj p (le_of_max_le_right hp)) (hi p (le_of_max_le_left hp) q (le_of_max_le_left hq))⟩
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨v,tends_ideal map hb hx u.property hxl hv⟩,?_⟩
    intro z hz hzl
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,he⟩ := hu (ε/2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hxl (δ/2) (half_pos hδ),
      Metric.tendsto_nhds.mp hzl (δ/2) (half_pos hδ),
      Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε), high u.property hzl hδ] with i hi hi' hvi hi₂
    have H : dist (klein (z i)) (klein (x i)) < δ := by
      simp only [Function.comp_apply] at hi hi'
      linarith [dist_triangle_right (klein (z i)) (klein (x i)) u.val]
    change dist (klein (f (z i))) v < ε
    simp only [Function.comp_apply] at hvi
    exact (dist_triangle _ (klein (f (x i))) _).trans_lt
      (by linarith [he _ _ _ hk (hx 0) rfl rfl hb _ (hz i) _ (hx i) hi₂ H])
  choose g hg using ex
  exact ⟨g,hg⟩
private theorem boundary_inverse {p : ideal K → ideal T} {q : ideal T → ideal K}
    (mf : Set.MapsTo f K T) (left : Set.LeftInvOn g f K)
    (ep : Extends K T f p) (eq : Extends T K g q) :
    Function.LeftInverse q p := by
  intro u
  obtain ⟨z,hz,h⟩ := approx_ideal u.property
  have h' := eq (p u) (f ∘ z) (fun i => mf (hz i)) (ep u z hz h)
  rw [show g ∘ f ∘ z = z from funext (fun i => left (hz i))] at h'
  exact Subtype.ext (tendsto_nhds_unique h' h)

private theorem map_null {p : ideal K → ideal T} {n m : V4} (ep : Extends K T f p)
    (hn : lorentz n n = 1) (inc : plane n ⊆ K) (planes : Set.MapsTo f (plane n) (plane m))
    (u : ideal K) (hu : lorentz (light u.val) n = 0) : lorentz (light (p u).val) m = 0 := by
  obtain ⟨z,hz,h⟩ := approx_ideal (circle_ideal hn (Set.Subset.refl _) u.property.2 hu)
  have he := ep u z (fun i => inc (hz i)) h
  have hc : Continuous (fun w : Space => lorentz (light w) m) := by
    change Continuous (fun w : Space => -(1*m 0)+w 0*m 1+w 1*m 2+w 2*m 3)
    fun_prop
  have zero (y : H) (hy : y ∈ plane m) : lorentz (light (klein y)) m = 0 := by
    change lorentz y.val m = 0 at hy
    change -(1*m 0)+(y.val 1/y.val 0)*m 1+(y.val 2/y.val 0)*m 2+(y.val 3/y.val 0)*m 3 = 0
    have hp := y.property.2
    field_simp
    unfold lorentz at hy
    linarith
  have h' := (hc.tendsto _).comp he
  exact tendsto_nhds_unique h' (tendsto_const_nhds.congr
    (fun i => (zero _ (planes (hz i))).symm))


theorem homeo (b : Bridge K T f g N) {base : H} (inside : base ∈ K) :
    ∃ ext : ideal K ≃ₜ ideal T, Extends K T f ext ∧
      ∀ u v, lorentz u u = 1 → lorentz v v = 1 → plane u ⊆ K → f '' plane u = plane v →
      ∀ w : ideal K, lorentz (light w.val) u = 0 ↔ lorentz (light (ext w).val) v = 0 := by
  obtain ⟨p,hp⟩ := extension b.pos b.src b.forward b.bounds
  obtain ⟨q,hq⟩ := extension b.pos b.dst b.back b.symm.bounds
  let ext : ideal K ≃ ideal T := ⟨p,q,boundary_inverse b.forward b.left hp hq,
    boundary_inverse b.back b.right hq hp⟩
  have continuous : Continuous ext := by
    apply Metric.continuous_iff.mpr
    intro a eps pos
    obtain ⟨δ,dp,mod⟩ := modulus b.pos (base.val 0) ((f base).val 0) (eps/2) (half_pos pos)
    refine ⟨δ,dp,fun c near => ?_⟩
    obtain ⟨x,hx,tx⟩ := approx_ideal a.property
    obtain ⟨y,hy,ty⟩ := approx_ideal c.property
    apply lt_of_le_of_lt _ (half_lt_self pos)
    refine le_of_tendsto ((hp c y hy ty).dist (hp a x hx tx)) ?_
    filter_upwards [(ty.dist tx).eventually (eventually_lt_nhds near),high c.property ty dp]
      with i hi high'
    exact (mod _ _ _ b.src inside rfl rfl b.bounds _ (hy i) _ (hx i) high' hi).le
  letI : CompactSpace (ideal K) := isCompact_iff_compactSpace.mp (compact_ideal K)
  refine ⟨continuous.homeoOfEquivCompactToT2,hp,?_⟩
  intro u v hu hv inc eq w
  have inc' : plane v ⊆ T := by rw [← eq]; exact Set.image_subset_iff.mpr (fun x hx => b.forward (inc hx))
  constructor
  · exact map_null hp hu inc (Set.image_subset_iff.mp eq.subset) w
  · have maps : Set.MapsTo g (plane v) (plane u) := by
      rw [← eq]
      rintro _ ⟨x,hx,rfl⟩
      rwa [b.left (inc hx)]
    have H := map_null hq hv inc' maps (ext w)
    change lorentz (light (ext w).val) v = 0 → lorentz (light (ext.symm (ext w)).val) u = 0 at H
    rw [ext.symm_apply_apply] at H
    exact H

end CFMPA.Coarse
