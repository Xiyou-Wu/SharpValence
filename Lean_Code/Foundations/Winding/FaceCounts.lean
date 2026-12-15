import Lean_Code.Foundations.Winding.Frontier

/-! R2. Count the directed sides of the induced complex.
Every directed edge is charged to a face. A triangle with just one
selected corner contributes one unit of slack. -/
namespace CFMP7.Winding.Radii
open Finset Ball
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z : V}
  {F : Finset (Tri V)} {S : Finset V} {t u : Tri V}

def induced (D : Ball.Complex V) (S : Finset V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ rim D p.1 p.2

theorem mem_induced : (x,y) ∈ induced D S ↔ x ∈ S ∧ y ∈ S ∧ rim D x y := by
  simp [induced]

def singleCorner (S : Finset V) (t : Tri V) := t.meets S ∧
  ¬((t.a ∈ S ∧ t.b ∈ S) ∨ (t.b ∈ S ∧ t.c ∈ S) ∨ (t.c ∈ S ∧ t.a ∈ S))

def hit (S : Finset V) (u : Mark V) :=
  (u.1.dart u.2).1 ∈ S ∧ (u.1.dart u.2).2 ∈ S

omit [Fintype V] in
theorem hit_count (S : Finset V) (t : Tri V) :
    (∑ i : Fin 3, if hit S (t,i) then 1 else 0) +
      (if singleCorner S t then 1 else 0) =
    (if t.meets S then 1 else 0) + 2 * (if t.inside S then 1 else 0) := by
  simp only [Fin.sum_univ_succ]
  by_cases ha : t.a ∈ S <;> by_cases hb : t.b ∈ S <;> by_cases hc : t.c ∈ S <;>
    simp [hit,Tri.dart,singleCorner,Tri.meets,Tri.inside,ha,hb,hc]

theorem face_counts (hq : Qualified D) (S : Finset V) :
    (induced D S).card + ((surface D).filter (singleCorner S)).card ≤
      incidentCount (surface D) S + 2*interiorCount (surface D) S := by
  have hs : induced D S ⊆ (((marks (surface D)).filter (hit S)).image
      (fun p => p.1.dart p.2)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hr⟩ := mem_induced.mp h
    obtain ⟨z,hz⟩ := ((show Balanced D from Ball.balanced hq) _ _ hr).1
    obtain ⟨t,ht,hw⟩ := surface_wedge.mpr hz
    obtain ⟨i,hi⟩ := Tri.wedge_dart hw
    exact mem_image.mpr ⟨(t,i),mem_filter.mpr ⟨mem_product.mpr ⟨ht,mem_univ _⟩,
      by simp [hit,hi,hx,hy]⟩,hi⟩
  have he := (card_le_card hs).trans card_image_le
  have eq := Finset.sum_congr (s₁ := surface D) rfl (fun t _ => hit_count S t)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_product (f := fun u : Mark V => if hit S u then (1 : ℕ) else 0)] at eq
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one] at eq
  unfold marks at he
  unfold incidentCount interiorCount
  exact (Nat.add_le_add_right he _).trans_eq eq


def touching (D : Ball.Complex V) (S : Finset V) :=
  (surface D).filter (fun t => t.meets S)

def lastCorner (S : Finset V) (x : V) (t : Tri V) :=
  ∃ y z, t.wedge x y z ∧ x ∉ S ∧ y ∉ S ∧ z ∈ S

omit [Fintype V] in
theorem last_unique (hx : lastCorner S x t) (hy : lastCorner S y u) (hne : x ≠ y) : t ≠ u := by
  rintro rfl
  obtain ⟨_,_,h1,h1'⟩ := hx
  obtain ⟨_,_,h2,h2'⟩ := hy
  unfold Tri.wedge at h1 h2
  grind

theorem single_exposed (hq : Qualified D) (h : exposed (touching D S) x y) :
    ∃ t ∈ (surface D).filter (singleCorner S), lastCorner S x t := by
  obtain ⟨⟨z,t,ht,hw⟩,hne⟩ := h
  obtain ⟨ht,hm⟩ := mem_filter.mp ht
  have hf := surface_wedge.mp ⟨_,ht,hw⟩
  obtain ⟨a,ha⟩ := ((show Balanced D from Ball.balanced hq) _ _ hf.left).2
  obtain ⟨u,hu,hw'⟩ := surface_wedge.mpr ha.rotate.rotate
  have hn : ¬u.meets S := fun h => hne ⟨_,u,mem_filter.mpr ⟨hu,h⟩,hw'⟩
  refine ⟨t,mem_filter.mpr ⟨ht,?_⟩,y,z,hw,?_⟩ <;>
    unfold Tri.wedge at hw hw' <;> unfold Tri.meets at hn hm
  · unfold singleCorner Tri.meets
    grind
  grind

theorem three_singles (hq : Qualified D) (hc : FanConnected D) (hl : LinkedRim D)
    (hs : S.Nonempty) (ho : ∃ t ∈ surface D, ¬t.meets S) :
    3 ≤ ((surface D).filter (singleCorner S)).card := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,c,hc'⟩ := hq.2.1 a
  obtain ⟨w,hw⟩ := ((show Balanced D from Ball.balanced hq) a b ⟨c,hc'⟩).1
  obtain ⟨t,ht,htw⟩ := surface_wedge.mpr hw
  have hn : (touching D S).Nonempty :=
    ⟨_,mem_filter.mpr ⟨ht,by unfold Tri.wedge at htw; unfold Tri.meets; grind⟩⟩
  have hsub : touching D S ⊆ surface D := filter_subset _ _
  obtain ⟨o,ho,hno⟩ := ho
  have hr := regular_rim hq
  obtain ⟨x,y,hxy⟩ := exposed_exists hsub hr hc hl hn
    ⟨_,ho,fun h => hno (mem_filter.mp h).2⟩
  obtain ⟨z,hyz⟩ := exposed_next hsub hr hc hxy
  obtain ⟨w,hzw⟩ := exposed_next hsub hr hc hyz
  obtain ⟨i,hi,hi'⟩ := single_exposed hq hxy
  obtain ⟨j,hj,hj'⟩ := single_exposed hq hyz
  obtain ⟨k,hk,hk'⟩ := single_exposed hq hzw
  have hij := last_unique hi' hj' (wedge_on hsub hxy.1.choose_spec).1.1.1
  have hjk := last_unique hj' hk' (wedge_on hsub hyz.1.choose_spec).1.1.1
  have hik := last_unique hi' hk' (by rintro rfl; exact hxy.2 hyz.1)
  have he : ({i,j,k} : Finset (Tri V)) ⊆ (surface D).filter (singleCorner S) := by
    exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  simpa [hij,hjk,hik] using card_le_card he

end
end CFMP7.Winding.Radii
