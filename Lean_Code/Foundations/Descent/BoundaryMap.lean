import Lean_Code.Foundations.Descent.KleinExtension

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Filter Topology
noncomputable section

theorem klein_inj : Function.Injective klein := by
  intro x y he
  have hh := norm_klein x
  rw [he,norm_klein] at hh
  have hp := x.property.2
  have hq := y.property.2
  have ht : x.val 0 = y.val 0 := by field_simp at hh; nlinarith
  have hs (i : Fin 3) : x.val i.succ = y.val i.succ := by
    rw [← klein_times,← klein_times,he,ht]
  exact Subtype.ext (funext (Fin.cases ht hs))

variable {d : H → H → ℝ} {K : Set H} {f g : H → H} {L : ℝ}

private theorem controlled_inv (hd : Distance d) (onto : f '' K = K)
    (hb : LipschitzBounds d K f L) :
    ∃ g : H → H, Set.MapsTo g K K ∧ Set.LeftInvOn g f K ∧ Set.RightInvOn g f K ∧
      LipschitzBounds d K g L := by
  classical
  have ex (y : K) : ∃ x ∈ K, f x = y.val := by
    exact show y.val ∈ f '' K from (by rw [onto]; exact y.property)
  choose q hq he using ex
  let g (y : H) := if h : y ∈ K then q ⟨y,h⟩ else y
  have mg : Set.MapsTo g K K := by
    intro y hy
    simpa [g,hy] using hq ⟨y,hy⟩
  have right : Set.RightInvOn g f K := by
    intro y hy
    simpa [g,hy] using he ⟨y,hy⟩
  have left : Set.LeftInvOn g f K := by
    intro x hx
    have H : f x ∈ K := by rw [← onto]; exact ⟨x,hx,rfl⟩
    have hu := (hb _ (mg H) _ hx).1
    rw [right H] at hu
    have hself : d (f x) (f x) = 0 := by
      have h := (hd (f x) (f x)).2
      rw [(f x).property.1,neg_neg] at h
      have hp := (hd (f x) (f x)).1
      refine le_antisymm (le_of_not_gt fun h' => ?_) hp
      have hl := (cosh_lt le_rfl hp).mpr h'
      rw [h,Real.cosh_zero] at hl
      exact lt_irrefl _ hl
    rw [hself,mul_zero] at hu
    have h := klein_lower hd (g (f x)) x
    rw [le_antisymm hu (hd _ _).1,Real.cosh_zero,sub_self,mul_zero] at h
    apply klein_inj
    apply dist_eq_zero.mp
    have hh := nonpos_of_mul_nonpos_left h (mul_pos (g (f x)).property.2 x.property.2)
    nlinarith
  refine ⟨g,mg,left,right,?_⟩
  intro x hx y hy
  have h := hb _ (mg hx) _ (mg hy)
  rw [right hx,right hy] at h
  exact h.symm

private theorem boundary_inverse {p q : ideal K → ideal K}
    (mf : Set.MapsTo f K K) (left : Set.LeftInvOn g f K)
    (ep : ExtendsTo K f p) (eq : ExtendsTo K g q) :
    Function.LeftInverse q p := by
  intro u
  obtain ⟨z,hz,h⟩ := approx_ideal u.property
  have h' := eq (p u) (f ∘ z) (fun i => mf (hz i)) (ep u z hz h)
  rw [show g ∘ f ∘ z = z from funext (fun i => left (hz i))] at h'
  exact Subtype.ext (tendsto_nhds_unique h' h)

private theorem map_null {p : ideal K → ideal K} {n m : V4} (ep : ExtendsTo K f p)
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

theorem boundary_map (hd : Distance d) (hk : Convex ℝ (klein '' K))
    (onto : f '' K = K) (hL : 1 ≤ L) (hb : LipschitzBounds d K f L) :
    ∃ e : ideal K ≃ ideal K, ExtendsTo K f e ∧
      ∀ n m, lorentz n n = 1 → lorentz m m = 1 → plane n ⊆ K →
        f '' plane n = plane m → ∀ u : ideal K,
          lorentz (light u.val) n = 0 ↔ lorentz (light (e u).val) m = 0 := by
  have mf : Set.MapsTo f K K := fun x hx => by rw [← onto]; exact ⟨x,hx,rfl⟩
  obtain ⟨g,mg,left,right,hg⟩ := controlled_inv hd onto hb
  obtain ⟨p,hp⟩ := klein_extension hd hk mf hL hb
  obtain ⟨q,hq⟩ := klein_extension hd hk mg hL hg
  have lp := boundary_inverse mf left hp hq
  have lq := boundary_inverse mg right hq hp
  let e : ideal K ≃ ideal K := ⟨p,q,lp,lq⟩
  refine ⟨e,hp,?_⟩
  intro n m hn hm inc planes u
  have hm' : plane m ⊆ K := by
    rw [← planes]
    exact Set.image_subset_iff.mpr fun x hx => mf (inc hx)
  have hf : Set.MapsTo f (plane n) (plane m) := Set.image_subset_iff.mp planes.subset
  have hi : Set.MapsTo g (plane m) (plane n) := by
    rw [← planes]
    rintro _ ⟨x,hx,rfl⟩
    rwa [left (inc hx)]
  refine ⟨map_null hp hn inc hf u,fun h => ?_⟩
  have rev := map_null hq hm hm' hi (p u) h
  rwa [lp u] at rev

end
end CFMP7.Descent.Rigidity
