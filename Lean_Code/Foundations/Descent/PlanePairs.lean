import Lean_Code.Foundations.Descent.BoundaryCross

/-! R1 §7. The length descent step only needs the two marked boundary
planes of one lifted edge. No flag triangulation of the deck map is
used for this step. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

variable {d : H → H → ℝ} {K : Set H} {f : H → H}

theorem separated_ends (hd : Distance d) {n m : V4} (hn : lorentz n n = 1)
    (hm : lorentz m m = 1) (sep : lorentz m n < -1) :
    ∃ x y, Ends n m x y := by
  let c := -lorentz m n
  let u := m+c • n
  let v := n+c • m
  have hc : 1 < c := by unfold c; linarith
  have un : lorentz u n = 0 := by unfold u c; rw [lorentz_add,lorentz_scale,hn]; ring
  have vm : lorentz v m = 0 := by
    unfold v c; rw [lorentz_add,lorentz_scale,hm,lorentz_swap n m]; ring
  have um : lorentz u m = 1-c^2 := by
    unfold u c; rw [lorentz_add,lorentz_scale,hm,lorentz_swap n m]; ring
  have vn : lorentz v n = 1-c^2 := by unfold v c; rw [lorentz_add,lorentz_scale,hn]; ring
  have uu : lorentz u u = 1-c^2 := by
    conv_lhs => arg 1; unfold u
    rw [lorentz_add,lorentz_scale,lorentz_swap m u,lorentz_swap n u,un,um]; ring
  have vv : lorentz v v = 1-c^2 := by
    conv_lhs => arg 1; unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap m v,lorentz_swap n v,vm,vn]; ring
  have uv : lorentz u v = c*(1-c^2) := by
    unfold u
    rw [lorentz_add,lorentz_scale,lorentz_swap m v,lorentz_swap n v,vm,vn]; ring
  obtain ⟨x,a,_,hx,_⟩ := timelike_lift (show lorentz u u < 0 by nlinarith)
  obtain ⟨y,b,_,hy,_⟩ := timelike_lift (show lorentz v v < 0 by nlinarith)
  refine ⟨x,y,sep,?_,?_,?_⟩
  · change lorentz x.val n = 0
    rw [hx,lorentz_scale,un,mul_zero]
  · change lorentz y.val m = 0
    rw [hy,lorentz_scale,vm,mul_zero]
  · have ea := x.property.1
    have eb := y.property.1
    rw [hx,lorentz_scale,lorentz_swap u (_ • _),lorentz_scale,uu] at ea
    rw [hy,lorentz_scale,lorentz_swap v (_ • _),lorentz_scale,vv] at eb
    have e : (lorentz x.val y.val)^2 = c^2 := by
      rw [hx,hy,lorentz_scale,lorentz_swap u (_ • _),lorentz_scale,lorentz_swap v u,uv]
      calc
        _ = c^2 * (a*(a*(1-c^2))) * (b*(b*(1-c^2))) := by ring
        _ = _ := by rw [ea,eb];ring
    have hp : lorentz x.val y.val < 0 := by
      have hh := (hd x y).2
      rw [Real.cosh_eq] at hh
      linarith [Real.exp_pos (d x y),Real.exp_pos (-d x y)]
    unfold c at e
    nlinarith

theorem min_plane_product (hd : Distance d) {n m : Fin 2 → V4}
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (m i) (m i) = 1)
    (sn : lorentz (n 1) (n 0) < -1) (sm : lorentz (m 1) (m 0) < -1)
    (G : H ≃ H) (iso : ∀ x y, d (G x) (G y) = d x y)
    (map : ∀ i, G '' plane (n i) = plane (m i)) :
    lorentz (m 1) (m 0) = lorentz (n 1) (n 0) := by
  obtain ⟨x,y,p⟩ := separated_ends hd (hn 0) (hn 1) sn
  obtain ⟨u,v,q⟩ := separated_ends hd (hm 0) (hm 1) sm
  have h := (unique_foot hd (hn 0) (hn 1) sn p.first p.second p.formula).1
  have h' := (unique_foot hd (hm 0) (hm 1) sm q.first q.second q.formula).1
  have hx : G x ∈ plane (m 0) := by rw [← map];exact ⟨_,p.first,rfl⟩
  have hy : G y ∈ plane (m 1) := by rw [← map];exact ⟨_,p.second,rfl⟩
  have hu : u ∈ G '' plane (n 0) := by rw [map];exact q.first
  have hv : v ∈ G '' plane (n 1) := by rw [map];exact q.second
  have he : d u v = d x y := by
    obtain ⟨u',hu',eu⟩ := hu
    obtain ⟨v',hv',ev⟩ := hv
    refine le_antisymm ((h'.2.2 _ hx _ hy).trans_eq (iso x y)) ?_
    rw [← eu,← ev,iso]
    exact h.2.2 _ hu' _ hv'
  have he' := (hd u v).2
  rw [he,(hd x y).2,p.formula,q.formula,neg_inj] at he'
  exact he'.symm

theorem pair_rigid (rig : Assembly.BoundaryRigidity) (hd : Distance d)
    (hk : Domain K) (null : NullAtInfinity K)
    {L : ℝ} (onto : f '' K = K) (hL : 1 ≤ L) (hb : LipschitzBounds d K f L)
    {n m : Fin 2 → V4} (hn : ∀ i, lorentz (n i) (n i) = 1)
    (hm : ∀ i, lorentz (m i) (m i) = 1)
    (sn : lorentz (n 1) (n 0) < -1) (sm : lorentz (m 1) (m 0) < -1)
    (inc : ∀ i, plane (n i) ⊆ K) (planes : ∀ i, f '' plane (n i) = plane (m i)) :
    lorentz (m 1) (m 0) = lorentz (n 1) (n 0) := by
  obtain ⟨e,mark,cross⟩ := rig d K hd hk null f L onto hL hb _ _ _ hn hm inc planes
  let p : ideal K → Space := fun x => x.val
  let q : ideal K → Space := fun x => (e x).val
  have ip : Function.Injective p := Subtype.val_injective
  have iq : Function.Injective q := ip.comp e.injective
  have mp (i) : plane (m i) ⊆ K := by
    rw [← planes]
    exact (Set.image_mono (inc i)).trans onto.subset
  have cp (i) : CircleSpan p (n i) :=
    circle_span (hn i) (inc i) (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  have cq (i) : CircleSpan q (m i) := by
    refine circle_span (hm i) (mp i) (fun x hx => ⟨e.symm ⟨x,hx⟩,?_⟩)
    simp [q]
  obtain ⟨_,_,hen⟩ := separated_ends hd (hn 0) (hn 1) sn
  obtain ⟨_,_,hem⟩ := separated_ends hd (hm 0) (hm 1) sm
  have sp := span_of_circles (hn 0) (hn 1) (hen.disjoint hd (hn 0) (hn 1)) (cp 0) (cp 1)
  have sq := span_of_circles (hm 0) (hm 1) (hem.disjoint hd (hm 0) (hm 1)) (cq 0) (cq 1)
  obtain ⟨a,b,c,ab,ac,bc⟩ := three_of_span sp
  obtain ⟨A,t,hA,ht,he⟩ := ideal_extension
    (fun x => x.property.2) (fun x => (e x).property.2) ip iq sp sq cross ab ac bc
  obtain ⟨G,hG⟩ := ambient_of_light A hA a.property.2 (e a).property.2 (ht a) (he a)
  exact min_plane_product hd hn hm sn sm G (ambient_distance hd A hA G hG)
    (fun i => map_circle A ht he (cp i) (cq i) (mark i) G hG)

end
end CFMP7.Descent.Rigidity
