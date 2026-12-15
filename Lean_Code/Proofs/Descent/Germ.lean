import Lean_Code.Proofs.Descent.Connected
import Mathlib.Topology.LocallyConstant.Basic

/-! A topological invariant for computing Euler characteristic on a glued
surface. A cocycle admits a potential near each point. Potentials take
values in the two-element field and are not assumed continuous. Only
their differences on overlaps are locally constant. -/
noncomputable section
namespace CFMPA.Descent.Germ
open Set Filter Topology
open scoped unitInterval
abbrev F := ZMod 2

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure Cocycle (X : Type) [TopologicalSpace X] where
  d : X → X → F
  chart : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ g : X → F,
    ∀ y ∈ U, ∀ z ∈ U, d y z = g z - g y

def Related (a b : Cocycle X) : Prop :=
  ∃ g : X → F, ∀ x, ∀ᶠ y in 𝓝 x, a.d x y - b.d x y = g y - g x

def Potential (a : Cocycle X) (p : Y → X) (h : Y → F) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, a.d (p x) (p y) = h y - h x

theorem diag (a : Cocycle X) (x : X) : a.d x x = 0 := by
  obtain ⟨_,_,hx,g,hg⟩ := a.chart x
  exact (hg _ hx _ hx).trans (sub_self _)

theorem Potential.pull {a : Cocycle X} {p : Y → X} {h : Y → F} (hh : Potential a p h)
    {f : Z → Y} (hf : Continuous f) : Potential a (p ∘ f) (h ∘ f) :=
  fun x => (hf.tendsto x).eventually (hh (f x))

theorem Potential.diff {a b : Cocycle X} {p : Y → X} {h k : Y → F}
    (hh : Potential a p h) (hk : Potential b p k) (hp : Continuous p)
    {g : X → F} (hg : ∀ x, ∀ᶠ y in 𝓝 x, a.d x y - b.d x y = g y - g x) :
    IsLocallyConstant (fun x => h x - k x - g (p x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [hh x,hk x,(hp.tendsto x).eventually (hg (p x))] with y hy ky gy
  rw [hy,ky] at gy
  linear_combination gy

theorem Potential.unique [PreconnectedSpace Y] {a : Cocycle X} {p : Y → X}
    {h k : Y → F} (hh : Potential a p h) (hk : Potential a p k) (x y : Y) :
    h x - k x = h y - k y := by
  have H : IsLocallyConstant (fun t => h t - k t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [hh t,hk t] with s h1 h2
    linear_combination h2 - h1
  exact H.apply_eq_of_preconnectedSpace x y

def relation (X : Type) [TopologicalSpace X] : Setoid (Cocycle X) where
  r := Related
  iseqv := by
    constructor
    · exact fun _ => ⟨fun _ => 0,fun _ => Eventually.of_forall fun _ => by simp⟩
    · rintro a b ⟨g,hg⟩
      refine ⟨fun x => -g x,fun x => ?_⟩
      filter_upwards [hg x] with y h
      linear_combination -h
    · rintro a b c ⟨g,hg⟩ ⟨h,hh⟩
      refine ⟨fun x => g x + h x,fun x => ?_⟩
      filter_upwards [hg x,hh x] with y hy hz
      linear_combination hy + hz

abbrev Class (X : Type) [TopologicalSpace X] := Quotient (relation X)

def pull (p : Y → X) (hp : Continuous p) (a : Cocycle X) : Cocycle Y where
  d x y := a.d (p x) (p y)
  chart x := by
    obtain ⟨U,hu,hx,g,hg⟩ := a.chart (p x)
    exact ⟨p ⁻¹' U,hu.preimage hp,hx,g ∘ p,fun y hy z hz => hg _ hy _ hz⟩

def pullClass (p : Y → X) (hp : Continuous p) : Class X → Class Y :=
  Quotient.map (pull p hp) (by
    rintro a b ⟨g,hg⟩
    exact ⟨g ∘ p,fun x => (hp.tendsto x).eventually (hg (p x))⟩)

theorem inv (h : X ≃ₜ Y) (a : Class X) :
    pullClass h h.continuous (pullClass h.symm h.symm.continuous a) = a := by
  obtain ⟨b,rfl⟩ := Quotient.exists_rep a
  apply Quotient.sound
  refine ⟨fun _ => 0,fun x => Eventually.of_forall fun y => ?_⟩
  simp [pull]

def invariant (h : X ≃ₜ Y) : Class X ≃ Class Y :=
  ⟨pullClass h.symm h.symm.continuous,pullClass h h.continuous,inv h,inv h.symm⟩

section Homotopy
variable {K : Type} [MetricSpace K] [CompactSpace K]

theorem homotopy (a : Cocycle X) (H : I × K → X) (hc : Continuous H)
    (start : ∃ h, Potential a (fun x => H (0,x)) h) :
    ∃ h, Potential a (fun x => H (1,x)) h := by
  choose U hu hm g hg using a.chart
  obtain ⟨δ,hd,sub⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun z => (hu z).preimage hc)
    (fun x _ => mem_iUnion.mpr ⟨H x,hm _⟩)
  obtain ⟨t,t0,mono,⟨N,hN⟩,inside⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun z : I => (Metric.isOpen_ball (x := z) (ε := δ)))
      (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self hd⟩)
  suffices ∀ n : ℕ, ∃ h, Potential a (fun x => H (t n,x)) h by
    simpa only [hN N le_rfl] using this N
  intro n
  induction n with
  | zero => rwa [t0]
  | succ n ih =>
    obtain ⟨h,hh⟩ := ih
    obtain ⟨s,hs⟩ := inside n
    have le := mono (Nat.le_succ n)
    have h1 := hs (left_mem_Icc.mpr le)
    have h2 := hs (right_mem_Icc.mpr le)
    refine ⟨fun x => h x + a.d (H (t n,x)) (H (t (n+1),x)),fun x => ?_⟩
    obtain ⟨z,hz⟩ := sub (s,x) trivial
    have near {u : I} (hu : u ∈ Metric.ball s δ) {y : K} (hy : y ∈ Metric.ball x δ) :
        H (u,y) ∈ U z :=
      hz (Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hu) (Metric.mem_ball.mp hy)))
    have hx : x ∈ Metric.ball x δ := Metric.mem_ball_self hd
    filter_upwards [hh x, Metric.ball_mem_nhds x hd] with y he hy
    rw [hg z _ (near h1 hx) _ (near h1 hy)] at he
    rw [hg z _ (near h2 hx) _ (near h2 hy),hg z _ (near h1 hy) _ (near h2 hy),
      hg z _ (near h1 hx) _ (near h2 hx)]
    linear_combination he

theorem convex_potential {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hs : IsCompact S) (hv : Convex ℝ S) (a : Cocycle X)
    (p : S → X) (hp : Continuous p) : ∃ h, Potential a p h := by
  by_cases hn : Nonempty S
  · haveI : CompactSpace S := isCompact_iff_compactSpace.mp hs
    obtain ⟨o⟩ := hn
    let h (z : I × S) : S := ⟨(1-z.1.val) • o.val + z.1.val • z.2.val,
      hv o.property z.2.property (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)⟩
    have hc : Continuous h := by unfold h; fun_prop
    have he (x : S) : h (0,x) = o := Subtype.ext (by simp [h])
    have hf (x : S) : h (1,x) = x := Subtype.ext (by simp [h])
    have h0 : Potential a (fun x => p (h (0,x))) (fun _ => 0) :=
      fun x => Eventually.of_forall fun y => by simp [he,diag]
    simpa only [Function.comp_apply,hf] using homotopy a (p ∘ h) (hp.comp hc) ⟨_,h0⟩
  · exact ⟨fun _ => 0,fun x => (hn ⟨x⟩).elim⟩

end Homotopy
end CFMPA.Descent.Germ
