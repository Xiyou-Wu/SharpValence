import Lean_Code.Proofs.Sharp.Puncture
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-! R2 Lemma 7.2. A basis of punctured connected neighbourhoods follows
from local surface charts, including at the triangulated vertices. -/
noncomputable section
namespace CFMPA.Sharp
open Set Filter Topology Metric OpenPartialHomeomorph

def SurfaceAtlas (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∃ e : OpenPartialHomeomorph Y (Fin 2 → ℝ), y ∈ e.source

private theorem puncture_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {U : Set X} {x : X} (hx : x ∈ U) (hu : U ⊆ e.source)
    (hc : IsPathConnected (U \ {x})) : IsPathConnected (e '' U \ {e x}) := by
  have he : e '' (U \ {x}) = e '' U \ {e x} := by
    ext z
    constructor
    · rintro ⟨y,⟨hy,hne⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,fun h => hne (e.injOn (hu hy) (hu hx) h)⟩
    rintro ⟨⟨y,hy,rfl⟩,hne⟩
    exact ⟨y,⟨hy,fun h => hne (congrArg e h)⟩,rfl⟩
  rw [← he]
  exact hc.image' (e.continuousOn.mono (diff_subset.trans hu))

theorem punctured_disk (x : Fin 2 → ℝ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball x r \ {x}) := by
  let e : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) := univBall x r
  have hc : IsPathConnected ((univ : Set (Fin 2 → ℝ)) \ {0}) := by
    rw [← compl_eq_univ_diff]
    apply isPathConnected_compl_singleton_of_one_lt_rank
    rw [rank_fin_fun]
    norm_num
  have he := puncture_image e (mem_univ _) (by simp [e]) hc
  have hi : e '' univ = ball x r := by
    rw [← show e.source = univ from univBall_source x r,e.image_source_eq_target]
    exact univBall_target x hr
  rwa [hi,show e 0 = x from univBall_apply_zero x r] at he

variable {Y : Type} [TopologicalSpace Y]

theorem SurfaceAtlas.basis (a : SurfaceAtlas Y) (y : Y) (U : Set Y) (hu : U ∈ 𝓝 y) :
    ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPathConnected (V \ {y}) := by
  obtain ⟨e,hy⟩ := a y
  have ht := e.map_source hy
  have hh : e.symm ⁻¹' U ∈ 𝓝 (e y) := e.symm.continuousAt ht (by rwa [e.left_inv hy])
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) hh)
  have hc := puncture_image e.symm (mem_ball_self hr) (hb.trans inter_subset_left)
    (punctured_disk (e y) hr)
  have hv := e.symm.image_mem_nhds ht (ball_mem_nhds (e y) hr)
  rw [e.left_inv hy] at hc hv
  refine ⟨_,hv,?_,hc⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hb hz).2

theorem SurfaceAtlas.punctured (a : SurfaceAtlas Y) : Punctured Y := by
  intro y U h
  obtain ⟨V,hv,hs,hc⟩ := a.basis y U h
  exact ⟨V,hv,hs,hc.isConnected.isPreconnected⟩

theorem SurfaceAtlas.no_isolated (a : SurfaceAtlas Y) :
    ∀ x : Y, ∀ U ∈ 𝓝 x, ∃ z ∈ U, z ≠ x := by
  intro x U h
  obtain ⟨V,_,hs,hc⟩ := a.basis x U h
  obtain ⟨z,hz,hne⟩ := hc.nonempty
  exact ⟨z,hs hz,hne⟩

end CFMPA.Sharp
