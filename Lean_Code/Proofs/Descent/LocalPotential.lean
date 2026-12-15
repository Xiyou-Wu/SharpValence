import Lean_Code.Proofs.Descent.Germ

/-! Reconstruct a topological class from local potentials on a finite
cover by compact pieces. The cover may have noninjective pieces. -/
noncomputable section
namespace CFMPA.Descent.Germ
open Set Filter Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [T2Space X]
    {J : Type} [Finite J] {K : J → Type} [∀ j, TopologicalSpace (K j)]
    [∀ j, CompactSpace (K j)] (q : ∀ j, K j → X)
    (cont : ∀ j, Continuous (q j)) (onto : ∀ x, ∃ j u, q j u = x)

omit [Finite J] [∀ j, CompactSpace (K j)] [T2Space X] in
def Models (h : ∀ j, K j → F) (g : X → F) (x : X) : Prop :=
  ∀ j u, q j u = x → ∀ᶠ v in 𝓝 u, h j v - h j u = g (q j v) - g x

include cont onto in
theorem lift_event {x : X} {P : X → Prop}
    (h : ∀ j u, q j u = x → ∀ᶠ v in 𝓝 u, P (q j v)) :
    ∀ᶠ y in 𝓝 x, P y := by
  have H (j) : ∀ᶠ y in 𝓝 x, ∀ v ∈ q j ⁻¹' {y}, P (q j v) :=
    (cont j).isClosedMap.eventually_nhds_fiber x (h j)
  filter_upwards [eventually_all.mpr H] with y hy
  obtain ⟨j,u,rfl⟩ := onto y
  exact hy j u rfl

include cont in
theorem models_near {x : X} {h : ∀ j, K j → F} {g : X → F}
    (hg : Models q h g x) : ∀ᶠ y in 𝓝 x, Models q h g y := by
  have H (j) : ∀ᶠ y in 𝓝 x, ∀ u ∈ q j ⁻¹' {y},
      ∀ᶠ v in 𝓝 u, h j v - h j u = g (q j v) - g (q j u) := by
    apply (cont j).isClosedMap.eventually_nhds_fiber
    intro u hu
    have e := hg j u hu
    filter_upwards [e,e.eventually_nhds] with v hv hev
    filter_upwards [hev] with w hw
    linear_combination hw - hv
  filter_upwards [eventually_all.mpr H] with y hy
  intro j u hu
  subst y
  exact hy j u rfl

include cont onto in
theorem models_compare {x : X} {h : ∀ j, K j → F} {g f : X → F}
    (hg : Models q h g x) (hf : Models q h f x) :
    ∀ᶠ y in 𝓝 x, g y - g x = f y - f x := by
  apply lift_event q cont onto
  intro j u hu
  filter_upwards [hg j u hu,hf j u hu] with v hv hu'
  exact hv.symm.trans hu'

variable [CompactSpace X]
include cont onto in
theorem descend (h : ∀ j, K j → F) (localModel : ∀ x, ∃ g, Models q h g x) :
    ∃ a : Cocycle X, ∀ j, Potential a (q j) (h j) := by
  choose g hg using localModel
  have small (x : X) : ∃ U : Set X, (x ∈ U ∧ IsOpen U) ∧
      closure U ⊆ {y | Models q h (g x) y} :=
    (hasBasis_opens_closure x).mem_iff.mp (models_near q cont (hg x))
  choose U hu sub using small
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hu x).2)
    (fun x _ => mem_iUnion.mpr ⟨x,(hu x).1⟩)
  have pick (x : X) : ∃ j : s, x ∈ closure (U j) := by
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨j,hj⟩,subset_closure hx⟩
  choose c hc using pick
  let d (x y : X) := g (c x) y - g (c x) x
  have chart (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ f : X → F,
      ∀ y ∈ V, ∀ z ∈ V, d y z = f z - f y := by
    have all : ∀ᶠ y in 𝓝 x, ∀ j : s, y ∈ closure (U j) → x ∈ closure (U j) := by
      apply eventually_all.mpr
      intro j
      by_cases e : x ∈ closure (U j)
      · exact Eventually.of_forall fun _ _ => e
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds e] with y hy
        exact fun he => (hy he).elim
    have compare (j : s) : ∀ᶠ y in 𝓝 x, x ∈ closure (U j) →
        g j y - g j x = g x y - g x x := by
      by_cases e : x ∈ closure (U j)
      · exact (models_compare q cont onto (sub j e) (hg x)).mono fun _ hz _ => hz
      exact Eventually.of_forall fun _ he => (e he).elim
    obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp (all.and (eventually_all.mpr compare))
    refine ⟨V,ho,hx,g x,?_⟩
    intro y hy z hz
    have e := (hv hy).1 (c y) (hc y)
    dsimp only [d]
    linear_combination (hv hz).2 (c y) e - (hv hy).2 (c y) e
  refine ⟨⟨d,chart⟩,fun j u => ?_⟩
  have e : Models q h (g (c (q j u))) (q j u) := sub _ (hc _)
  exact (e j u rfl).mono fun _ h' => h'.symm

omit [CompactSpace X] in
include cont onto in
theorem related_of_diff {a b : Cocycle X} {h k : ∀ j, K j → F}
    (hh : ∀ j, Potential a (q j) (h j)) (hk : ∀ j, Potential b (q j) (k j))
    (g : X → F) (c : J → F) (he : ∀ j u, h j u - k j u = c j + g (q j u)) :
    Related a b := by
  refine ⟨g,fun x => lift_event q cont onto ?_⟩
  intro j u hu
  subst x
  filter_upwards [hh j u,hk j u] with v hv hw
  rw [hv,hw]
  linear_combination he j v - he j u

end CFMPA.Descent.Germ
