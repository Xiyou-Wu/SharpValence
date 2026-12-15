import Lean_Code.Foundations.Shared.Chart

/-! Gluing local distances without a separate universal covering.
A chart contributes a pseudometric which collapses the complement of
a closed inner ball. Take a finite maximum over a compact subcover. -/
noncomputable section
namespace CFMP7.Descent
open Set Filter
open scoped Topology Classical
variable {X : Type} [TopologicalSpace X]

structure Patch (X : Type) [TopologicalSpace X] where
  U : Set X
  d : X → X → ℝ
  center : X
  r : ℝ
  pos : 0 < r
  inside : center ∈ U
  nonneg : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ d x y
  sep : ∀ x ∈ U, ∀ y ∈ U, d x y = 0 ↔ x = y
  symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x
  tri : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, d x z ≤ d x y + d y z
  small : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → {y | y ∈ U ∧ d x y < ε} ∈ 𝓝 x
  base : ∀ x ∈ U, ∀ s ∈ 𝓝 x, ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ U, d x y < ε → y ∈ s
  shut : IsClosed {y | y ∈ U ∧ d center y ≤ r}

namespace Patch
variable (p : Patch X) {x y z : X}
def core := {x | x ∈ p.U ∧ p.d p.center x < p.r}
def w (x : X) := if x ∈ p.U then max (p.r - p.d p.center x) 0 else 0
def cost (x y : X) :=
  if x ∈ p.U ∧ y ∈ p.U then min (p.d x y) (p.w x + p.w y) else p.w x + p.w y

theorem w_nonneg (x) : 0 ≤ p.w x := by unfold w; split; exact le_max_right _ _; exact le_rfl
theorem w_pos (hx : x ∈ p.core) : 0 < p.w x := by
  rw [w,if_pos hx.1]
  exact (sub_pos.mpr hx.2).trans_le (le_max_left _ _)
theorem w_le (hx : x ∈ p.U) (hy : y ∈ p.U) : p.w x ≤ p.d x y + p.w y := by
  rw [w,w,if_pos hx,if_pos hy]
  exact max_le (by linarith [p.tri _ p.inside _ hx _ hy,le_max_left (p.r - p.d p.center y) 0])
    (add_nonneg (p.nonneg _ hx _ hy) (le_max_right _ _))

theorem zero (x) : p.cost x x = 0 := by
  by_cases hx : x ∈ p.U
  · rw [cost,if_pos ⟨hx,hx⟩,(p.sep _ hx _ hx).mpr rfl,
      min_eq_left (add_nonneg (p.w_nonneg _) (p.w_nonneg _))]
  · simp [cost,w,hx]

theorem comm (x y) : p.cost x y = p.cost y x := by
  unfold cost
  rw [add_comm]
  by_cases h : x ∈ p.U ∧ y ∈ p.U
  · rw [if_pos h,if_pos h.symm,p.symm _ h.1 _ h.2]
  · rw [if_neg h,if_neg (mt And.symm h)]

theorem le_sum (x y) : p.cost x y ≤ p.w x + p.w y := by
  unfold cost; split
  · exact min_le_right _ _
  · exact le_rfl

theorem cases_cost (x y) : p.cost x y = p.w x + p.w y ∨
    x ∈ p.U ∧ y ∈ p.U ∧ p.cost x y = p.d x y := by
  unfold cost
  split
  · next h =>
      rcases le_total (p.d x y) (p.w x+p.w y) with l | l
      · exact .inr ⟨h.1,h.2,min_eq_left l⟩
      · exact .inl (min_eq_right l)
  · exact .inl rfl

theorem lip (x y) : p.w x ≤ p.cost x y + p.w y := by
  rcases p.cases_cost x y with h | ⟨hx,hy,h⟩
  · linarith [p.w_nonneg y]
  · rw [h]; exact p.w_le hx hy

theorem triangle (x y z) : p.cost x z ≤ p.cost x y + p.cost y z := by
  rcases p.cases_cost x y with h|⟨hx,hy,h⟩
  · linarith only [h,p.le_sum x z,p.lip z y,p.comm z y]
  rcases p.cases_cost y z with k|⟨_,hz,k⟩
  · linarith only [k,p.le_sum x z,p.lip x y]
  rw [h,k,cost,if_pos ⟨hx,hz⟩]
  exact (min_le_left _ _).trans (p.tri _ hx _ hy _ hz)

theorem exact_core (hx : x ∈ p.core) :
    ∀ᶠ z : X × X in 𝓝 (x,x), p.cost z.1 z.2 = p.d z.1 z.2 := by
  let S := {y | y ∈ p.U ∧ p.d x y < p.w x / 3}
  have hs : S ∈ 𝓝 x := p.small x hx.1 _ (by linarith [p.w_pos hx])
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hs hs] with z hz
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hz
  rw [cost,if_pos ⟨ha,hc⟩]
  apply min_eq_left
  linarith only [hb,hd,p.w_le hx.1 ha,p.w_le hx.1 hc,
    p.symm _ hx.1 _ ha,p.tri _ ha _ hx.1 _ hc,p.w_pos hx]

theorem near (hx : x ∈ p.core) (s : Set X) (hs : s ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, p.cost x y < ε → y ∈ s := by
  obtain ⟨δ,hd,hδ⟩ := p.base _ hx.1 s hs
  refine ⟨min δ (p.w x),lt_min hd (p.w_pos hx),fun y hy => ?_⟩
  rcases p.cases_cost x y with h|⟨_,hu,h⟩
  · linarith [p.w_nonneg y,min_le_right δ (p.w x)]
  · exact hδ y hu (h ▸ hy.trans_le (min_le_left _ _))

end Patch
end CFMP7.Descent
