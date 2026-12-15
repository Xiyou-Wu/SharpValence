import Lean_Code.Foundations.Descent.PatchComparison
import Lean_Code.Foundations.Descent.PatchGeodesic

noncomputable section
namespace CFMP7.Descent.Patch
open Set Filter Spec Realization Real
open scoped Topology
variable {X : Type} [TopologicalSpace X] {bd : Set X} {p q : Patch X}

private theorem stretch {D : ℝ} (hd : 0 ≤ D) (γ : ℝ → X) (hγ : ∀ t ∈ Icc 0 D, γ t ∈ q.U)
    (law : ∀ t ∈ Icc 0 D, ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc 0 D, dist s t < r →
      q.d (γ t) (γ s) = |t-s|) : q.d (γ 0) (γ D) ≤ D := by
  let F (t) := q.d (γ 0) (γ t)
  have hc : ContinuousOn F (Icc 0 D) := by
    intro t ht
    obtain ⟨r,hr,h⟩ := law t ht
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    refine ⟨min r ε,lt_min hr hε,?_⟩
    intro s hs hst
    obtain ⟨hl,hu⟩ := lt_min_iff.mp hst
    have H := h s hs hl
    rw [Real.dist_eq,abs_sub_comm,← H] at hu
    have z := hγ 0 (left_mem_Icc.mpr hd)
    have h1 := q.tri _ z _ (hγ t ht) _ (hγ s hs)
    have h2 := q.tri _ z _ (hγ s hs) _ (hγ t ht)
    rw [q.symm _ (hγ s hs) _ (hγ t ht)] at h2
    rw [Real.dist_eq,abs_lt]
    unfold F
    constructor <;> linarith
  let S := {t | F t ≤ t}
  have closed : IsClosed (S ∩ Icc 0 D) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hc continuousOn_id
  have H : Icc 0 D ⊆ S := by
    have z := hγ 0 (left_mem_Icc.mpr hd)
    apply closed.Icc_subset_of_forall_mem_nhdsWithin
      (show (0:ℝ) ∈ S from ((q.sep _ z _ z).mpr rfl).le)
    rintro t ⟨ht,hl,hr⟩
    obtain ⟨r,hp,h⟩ := law t ⟨hl,hr.le⟩
    have hu : ∀ᶠ s in 𝓝[>] t, t < s ∧ s < D ∧ dist s t < r :=
      Eventually.and self_mem_nhdsWithin
        (((eventually_lt_nhds hr).and (Metric.ball_mem_nhds _ hp)).filter_mono nhdsWithin_le_nhds)
    filter_upwards [hu] with s hst
    have hs : s ∈ Icc 0 D := ⟨hl.trans hst.1.le,hst.2.1.le⟩
    have hh := h s hs hst.2.2
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hst.1)] at hh
    change q.d (γ 0) (γ t) ≤ t at ht
    change q.d (γ 0) (γ s) ≤ s
    linarith only [q.tri _ z _ (hγ t ⟨hl,hr.le⟩) _ (hγ s hs),hh,ht]
  exact H (right_mem_Icc.mpr hd)

theorem local_le (hp : p.Models bd)
    (a : ∀ x ∈ p.U, x ∈ q.U → ∀ᶠ y in 𝓝 x, p.d x y = q.d x y)
    (x : X) (hx : x ∈ p.U) (hx' : x ∈ q.U) :
    ∀ᶠ z : X × X in 𝓝 (x,x), q.d z.1 z.2 ≤ p.d z.1 z.2 := by
  obtain ⟨r,hr,incl⟩ := p.base _ hx q.U
    (mem_of_superset (q.small _ hx' 1 zero_lt_one) fun _ h => h.1)
  rw [nhds_prod_eq]
  have sub := p.small x hx (r/4) (by linarith)
  filter_upwards [prod_mem_prod sub sub]
  rintro ⟨y,z⟩ ⟨⟨hy,hy'⟩,hz,hz'⟩
  obtain ⟨γ,h0,h1,hγ,law⟩ := hp.geodesic hy hz
  have pos := p.nonneg _ hy _ hz
  have hq (t) (ht : t ∈ Icc 0 (p.d y z)) : γ t ∈ q.U := by
    apply incl _ (hγ t ht)
    have H := law 0 (left_mem_Icc.mpr pos) t ht
    rw [h0,zero_sub,abs_neg,abs_of_nonneg ht.1] at H
    have hu := p.tri _ hy _ hx _ hz
    rw [p.symm _ hy _ hx] at hu
    linarith only [p.tri _ hx _ hy _ (hγ t ht),ht.2,hu,hy',hz',H,hr]
  have hl (t) (ht : t ∈ Icc 0 (p.d y z)) : ∃ ε : ℝ, 0 < ε ∧
      ∀ s ∈ Icc 0 (p.d y z), dist s t < ε → q.d (γ t) (γ s) = |t-s| := by
    obtain ⟨d,hd,hs⟩ := p.base _ (hγ _ ht) _ (a _ (hγ _ ht) (hq _ ht))
    refine ⟨d,hd,?_⟩
    intro s h st
    rw [Real.dist_eq,abs_sub_comm,← law t ht s h] at st
    exact (hs _ (hγ s h) st).symm.trans (law t ht s h)
  simpa only [h0,h1] using stretch pos γ hq hl

theorem atlas_of_pieces {T I : Type} [Fintype T] [Nonempty T] {P : Pairing T}
    {G : T → Realization.Gram} (c : Compatible P G) (p : I → Patch (Glued c))
    (all : ∀ x, ∃ i, (p i).center = x)
    (models : ∀ i, (p i).Models (boundary c))
    (localIso : ∀ i, OnPieces c (p i)) : Atlas c := by
  refine atlas c p ?a all models ?_
  case a =>
    intro i j x hx hy
    filter_upwards [local_le (models i) (agree_center (localIso i) (localIso j)) x hx hy,
      local_le (models j) (agree_center (localIso j) (localIso i)) x hy hx] with z h k
    exact le_antisymm k h
  · intro t x
    obtain ⟨i,hi⟩ := all (point c t x)
    have h : point c t x ∈ (p i).U := hi ▸ (p i).inside
    obtain ⟨U,hu,hx,H⟩ := localIso i t x h
    exact ⟨i,U,hu,hx,h,H⟩
end CFMP7.Descent.Patch
