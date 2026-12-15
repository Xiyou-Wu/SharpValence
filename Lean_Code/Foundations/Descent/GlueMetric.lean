import Lean_Code.Foundations.Descent.LocalMetric
import Lean_Code.Foundations.Shared.Spec

noncomputable section
namespace CFMP7.Descent.Patch
open Set Filter
open scoped Topology Classical
variable {X I : Type} [TopologicalSpace X] (p : I → Patch X)

def Agree : Prop := ∀ i j x, x ∈ (p i).U → x ∈ (p j).U →
  ∀ᶠ z : X × X in 𝓝 (x,x), (p i).d z.1 z.2 = (p j).d z.1 z.2

theorem bound (a : Agree p) (i j : I) (x) (hx : x ∈ (p i).U) :
    ∀ᶠ z : X × X in 𝓝 (x,x), (p j).cost z.1 z.2 ≤ (p i).d z.1 z.2 := by
  have H (k) (h : x ∈ (p k).U) : ∀ᶠ z : X × X in 𝓝 (x,x),
      z.1 ∈ (p k).U ∧ z.2 ∈ (p k).U := by
    have hh : (p k).U ∈ 𝓝 x := mem_of_superset ((p k).small _ h 1 zero_lt_one) fun _ h => h.1
    rw [nhds_prod_eq]
    exact prod_mem_prod hh hh
  by_cases hj : x ∈ (p j).U
  · filter_upwards [H j hj,a i j x hx hj] with z hz he
    rw [cost,if_pos hz,he]
    exact min_le_left _ _
  have hs : ∀ᶠ u in 𝓝 x, (p j).w u = 0 := by
    have H' := (p j).shut.isOpen_compl.mem_nhds (x := x) (fun h => hj h.1)
    filter_upwards [H'] with u hu
    unfold w
    split
    · next hu' =>
        exact max_eq_right (sub_nonpos.mpr (le_of_not_ge (fun h => hu ⟨hu',h⟩)))
    · rfl
  have hh : ∀ᶠ z : X × X in 𝓝 (x,x), (p j).w z.1 = 0 ∧ (p j).w z.2 = 0 := by
    rw [nhds_prod_eq]; exact prod_mem_prod hs hs
  filter_upwards [H i hx,hh] with z hz h
  refine ((p j).le_sum _ _).trans ?_
  rw [h.1,h.2,add_zero]
  exact (p i).nonneg _ hz.1 _ hz.2

variable {s : Finset I} (ne : s.Nonempty)
def maxCost (x y : X) := s.sup' ne (fun i => (p i).cost x y)

theorem sub (x y : X) (i) (hi : i ∈ s) : (p i).cost x y ≤ maxCost p ne x y :=
  Finset.le_sup' (fun j => (p j).cost x y) hi

theorem tri_max (x y z : X) : maxCost p ne x z ≤ maxCost p ne x y + maxCost p ne y z := by
  apply Finset.sup'_le
  intro i hi
  exact ((p i).triangle _ _ _).trans (add_le_add (sub p ne x y i hi) (sub p ne y z i hi))

variable (a : Agree p) (cover : ∀ x, ∃ i ∈ s, x ∈ (p i).core)
include a cover in
theorem max_eq (i) (x) (hx : x ∈ (p i).U) :
    ∀ᶠ z : X × X in 𝓝 (x,x), maxCost p ne z.1 z.2 = (p i).d z.1 z.2 := by
  obtain ⟨k,hk,hxk⟩ := cover x
  have H := Filter.eventually_all.mpr fun j : ↥s => bound p a i j.val x hx
  filter_upwards [H,(p k).exact_core hxk,a k i x hxk.1 hx] with z hz he ha
  refine le_antisymm (Finset.sup'_le _ _ (fun j hj => hz ⟨j,hj⟩)) ?_
  rw [← ha,← he]
  exact sub p ne _ _ k hk

include cover in
theorem opens (x : X) (U : Set X) (h : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, maxCost p ne x y < r → y ∈ U := by
  obtain ⟨i,hi,hx⟩ := cover x
  obtain ⟨r,hr,hh⟩ := (p i).near hx _ h
  exact ⟨r,hr,fun y hy => hh y ((sub p ne _ _ i hi).trans_lt hy)⟩



include a cover in
theorem compatible_topology (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ y, maxCost p ne x y < r → y ∈ U := by
  refine ⟨fun h x hx => opens p ne cover x _ (h.mem_nhds hx), fun h => ?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨r,hr,sub⟩ := h x hx
  obtain ⟨i,hi,hu⟩ := cover x
  have H : Tendsto (fun y => (x,y)) (𝓝 x) (𝓝 (x,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : ∀ᶠ y in 𝓝 x, maxCost p ne x y = (p i).d x y :=
    H.eventually (max_eq p ne a cover i x hu.1)
  filter_upwards [he,(p i).small _ hu.1 _ hr] with y he hy
  exact sub y (he.trans_lt hy.2)

include cover in
theorem separates (x y : X) (h : maxCost p ne x y = 0) : x = y := by
  obtain ⟨i,hi,hx⟩ := cover x
  have hb := (sub p ne x y i hi).trans_eq h
  rcases (p i).cases_cost x y with h|⟨hx',hy,h⟩
  · linarith [(p i).w_pos hx,(p i).w_nonneg y]
  · exact ((p i).sep _ hx' _ hy).mp (le_antisymm (h ▸ hb) ((p i).nonneg _ hx' _ hy))

def metric (a : Agree p) (cover : ∀ x, ∃ i ∈ s, x ∈ (p i).core) : MetricSpace X :=
  MetricSpace.ofDistTopology (maxCost p ne)
    (fun x => by simp [maxCost,zero])
    (fun x y => by simp only [maxCost,comm _ x y])
    (tri_max p ne) (compatible_topology p ne a cover) (separates p ne cover)

include a in
theorem glue [CompactSpace X] [Nonempty X] (all : ∀ x, ∃ i, (p i).center = x) :
    ∃ m : MetricSpace X, Spec.metricTopology m = (inferInstance : TopologicalSpace X) ∧
      ∀ i x, x ∈ (p i).U → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, ∀ z ∈ U, (letI := m; dist y z) = (p i).d y z := by
  have H : Set.univ ⊆ ⋃ i, interior (p i).core := by
    intro x _
    obtain ⟨i,rfl⟩ := all x
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr
      ((p i).small _ (p i).inside _ (p i).pos)⟩
  obtain ⟨u,hu⟩ := isCompact_univ.elim_finite_subcover _ (fun i => isOpen_interior) H
  have hh (x : X) : ∃ i ∈ u, x ∈ (p i).core := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hu (mem_univ x))
    obtain ⟨h,h'⟩ := mem_iUnion.mp hi
    exact ⟨i,h,interior_subset h'⟩
  obtain ⟨k,hk,_⟩ := hh (Classical.arbitrary X)
  have hn : u.Nonempty := ⟨k,hk⟩
  refine ⟨metric p hn a hh,rfl,fun i x hx => ?_⟩
  have H' := max_eq p hn a hh i x hx
  rw [nhds_prod_eq] at H'
  obtain ⟨A,hA,B,hB,hsub⟩ := Filter.mem_prod_iff.mp H'
  refine ⟨interior (A ∩ B),isOpen_interior,mem_interior_iff_mem_nhds.mpr
    (inter_mem hA hB),fun y hy z hz => ?_⟩
  exact hsub (show (y,z) ∈ A ×ˢ B from ⟨(interior_subset hy).1,(interior_subset hz).2⟩)

end CFMP7.Descent.Patch
