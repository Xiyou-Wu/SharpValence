import Lean_Code.Foundations.Geometry.DevelopBound

/-! Compactness along the actual face graph. Bounds depend on the block,
so no finite diameter assumption enters the diagonal limit. -/
noncomputable section
namespace CFMP7.Frame.Develop
open Realization Spec Real Filter
open scoped Topology
variable {I J : Type}

def Adjacent (a : J → Idx → I) (j k : J) : Prop :=
  ∃ i l, i ≠ l ∧ a k i ∈ Set.range (a j) ∧ a k l ∈ Set.range (a j)

def PositiveSum (q : Idx → V4) (x : Vec) : V4 := ∑ i, x i • q i

def Separated (a : J → Idx → I) (q : I → V4) (j k : J) : Prop :=
  ∀ x y : Vec, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    PositiveSum (q ∘ a j) x ≠ PositiveSum (q ∘ a k) y

structure Layout (a : J → Idx → I) (A : J → Realization.Gram) (s : ℕ → I → V4) : Prop where
  onto : ∀ i, ∃ j k, a j k = i
  connected : ∀ root : J, ∀ P : J → Prop, P root →
    (∀ j k, P j → Adjacent a j k → P k) → ∀ j, P j
  unit : ∀ i, ∀ᶠ n in atTop, lorentz (s n i) (s n i) = 1
  nonneg : ∀ i, ∀ᶠ n in atTop, 0 ≤ s n i 0
  gap : ∀ i l, i ≠ l → ∀ᶠ n in atTop, lorentz (s n i) (s n l) ≤ -1
  gram : ∀ j i l, Tendsto (fun n => lorentz (s n (a j i)) (s n (a j l))) atTop (𝓝 ((A j).g i l))
  separated : ∀ j k, j ≠ k → ∀ᶠ n in atTop, Separated a (s n) j k

namespace Layout
variable {a : J → Idx → I} {A : J → Realization.Gram} {s : ℕ → I → V4}

def Small (s : ℕ → I → V4) (i : I) := ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, s n i 0 ≤ B

variable (h : Layout a A s)
include h in
theorem grow (j : J) (i l : Idx) (hil : i ≠ l) (hi : Small s (a j i))
    (hl : Small s (a j l)) (m : Idx) : Small s (a j m) := by
  obtain ⟨b,hb,hb'⟩ := hi
  obtain ⟨c,hc,hc'⟩ := hl
  obtain ⟨g,hg,hg'⟩ := exists_between ((A j).off i l hil)
  let ε := -1-g
  have he : 0 < ε := sub_pos.mpr hg'
  let B := b+c
  have hB : 0 < B := add_pos hb hc
  let H := 1 + |(A j).g i m| + |(A j).g l m|
  have hH : 0 < H := by unfold H; positivity
  have p : -H < (A j).g i m := by unfold H; linarith [neg_abs_le ((A j).g i m),abs_nonneg ((A j).g l m)]
  have q : -H < (A j).g l m := by unfold H; linarith [neg_abs_le ((A j).g l m),abs_nonneg ((A j).g i m)]
  refine ⟨1 + (8 * B * H + (2*B)^2) / ε,by positivity,?_⟩
  filter_upwards [h.unit (a j i),h.unit (a j l),h.unit (a j m),
    h.nonneg (a j i),h.nonneg (a j l),h.nonneg (a j m),hb',hc',
    (h.gram j i l).eventually (eventually_lt_nhds hg),
    (h.gram j i m).eventually (eventually_gt_nhds p),
    (h.gram j l m).eventually (eventually_gt_nhds q)] with n hu hv hw pu pv pw bu bv gg gp gq
  exact adjacent_bound he hB hH hu hv hw (by unfold ε; linarith) pu pv pw
    (bu.trans (le_add_of_nonneg_right hc.le)) (bv.trans (le_add_of_nonneg_left hb.le))
    (by linarith) (by linarith)

include h in
theorem all_small (root : J) (h0 : Small s (a root 0)) (h1 : Small s (a root 1)) :
    ∀ i, Small s i := by
  have H (j : J) : ∀ i, Small s (a j i) := by
    refine h.connected root (fun j => ∀ i, Small s (a j i))
      (h.grow root 0 1 (by decide) h0 h1) ?_ j
    rintro u v hu ⟨i,l,ne,⟨k,hk⟩,⟨m,hm⟩⟩
    exact h.grow v i l ne (hk ▸ hu k) (hm ▸ hu m)
  intro i
  obtain ⟨j,l,rfl⟩ := h.onto i
  exact H j l

include h in
theorem subseq [Countable I] (root : J) (h0 : Small s (a root 0)) (h1 : Small s (a root 1)) :
    ∃ (n : I → V4) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i, Tendsto (fun k => s (φ k) i) atTop (𝓝 (n i)) := by
  choose B hB hb using h.all_small root h0 h1
  let L (n : ℕ) (u : I × Idx) := s n u.1 u.2
  obtain ⟨l,_,φ,hφ,ht⟩ := Limits.diagonal L (fun u => -(B u.1+1)) (fun u => B u.1+1)
    (fun u => by linarith [hB u.1]) (by
      intro u
      filter_upwards [h.unit u.1,h.nonneg u.1,hb u.1] with k hk hp hbk
      exact ⟨(boxed hk hp hbk).1 u.2,(boxed hk hp hbk).2 u.2⟩)
  exact ⟨fun i a => l (i,a),φ,hφ,fun i => tendsto_pi_nhds.mpr fun k =>
    tendsto_pi_nhds.mp ht (i,k)⟩

theorem limit_inner {s : ℕ → V4} {t : ℕ → V4} {u v : V4} (hs : Tendsto s atTop (𝓝 u))
    (ht : Tendsto t atTop (𝓝 v)) :
    Tendsto (fun n => lorentz (s n) (t n)) atTop (𝓝 (lorentz u v)) := by
  have H : Continuous (fun p : V4 × V4 => lorentz p.1 p.2) := by unfold lorentz; fun_prop
  exact (H.tendsto (u,v)).comp (hs.prodMk_nhds ht)

include h in
theorem limits {n : I → V4} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hs : ∀ i, Tendsto (fun k => s (φ k) i) atTop (𝓝 (n i))) :
    (∀ i, lorentz (n i) (n i) = 1) ∧ (∀ i, 0 ≤ n i 0) ∧
    (∀ i l, i ≠ l → lorentz (n i) (n l) ≤ -1) ∧
    ∀ j i l, lorentz (n (a j i)) (n (a j l)) = (A j).g i l := by
  refine ⟨fun i => tendsto_nhds_unique_of_eventuallyEq (limit_inner (hs i) (hs i))
    tendsto_const_nhds (hφ.tendsto_atTop.eventually (h.unit i)),?_,?_,?_⟩
  · intro i
    exact ge_of_tendsto (tendsto_pi_nhds.mp (hs i) 0)
      (hφ.tendsto_atTop.eventually (h.nonneg i))
  · intro i l ne
    exact le_of_tendsto (limit_inner (hs i) (hs l)) (hφ.tendsto_atTop.eventually (h.gap i l ne))
  · intro j i l
    exact tendsto_nhds_unique (limit_inner (hs _) (hs _)) ((h.gram j i l).comp hφ.tendsto_atTop)

end Layout
end CFMP7.Frame.Develop
