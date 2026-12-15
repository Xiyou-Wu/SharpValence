import Lean_Code.Proofs.Local.TwinMetric

/-! R2 §3. Every compact metric hyperbolic manifold with nonempty totally
geodesic boundary embeds isometrically in a compact boundaryless double,
with an explicit half-ball description along the boundary. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Metric Set Real Topology

namespace Twins
variable {Y : Type} [MetricSpace Y] {bd : Set Y} [Nonempty bd] {y : Y}

theorem good_of_onto {W : Type} [MetricSpace W] {r : ℝ} (hr : 0 < r)
    {f : Model → W} (hs : SurjOn f (ball centre r) (ball (f centre) r))
    (hm : ∀ u ∈ ball centre r, ∀ v ∈ ball centre r, dist (f u) (f v) = dist u v) :
    Good r centre f := by
  refine ⟨⟨?_,?_,hs⟩,hm⟩
  · intro u hu
    rw [mem_ball,hm _ hu _ (mem_ball_self hr)]
    exact hu
  intro u hu v hv he
  exact dist_eq_zero.mp ((hm _ hu _ hv).symm.trans (dist_eq_zero.mpr he))

namespace Patch
variable (p : Patch bd y)

theorem extended_good (hy : y ∈ bd) : Good (p.r/4) centre p.extend := by
  apply good_of_onto (by linarith [p.pos])
  · rw [p.centre_image]; exact p.extended_onto hy
  exact fun _ hu _ hv => p.extended_metric hy hu hv

theorem extended_sides (h : ∀ z, LocalChart bd z) (hy : y ∈ bd) {u : Model}
    (hu : u ∈ ball centre (p.r/4)) :
    (p.extend u ∈ range (sheet bd true) ↔ 0 ≤ axis u) ∧
    (p.extend u ∈ sheet bd true '' bd ↔ axis u = 0) := by
  rcases le_or_gt 0 (axis u) with ha|ha
  · rw [p.above ha]
    refine ⟨iff_of_true (mem_range_self _) ha,?_,fun he => ?_⟩
    · rintro ⟨z,hz,he⟩
      have hh := (iso bd true).injective he
      subst z
      exact ((p.rim _ (p.small hu ha)).mp hz).2
    exact ⟨_,(p.rim _ (p.small hu ha)).mpr ⟨hy,he⟩,rfl⟩
  rw [p.below ha]
  have hn : p.q (flip u) ∉ bd := by
    intro hh
    have hz := ((p.rim _ (p.small (flip_ball hu)
      (by rw [flip_axis];linarith))).mp hh).2
    rw [flip_axis] at hz
    exact ha.ne (neg_eq_zero.mp hz)
  have he : sheet bd false (p.q (flip u)) ∉ range (sheet bd true) := by
    rintro ⟨z,hz⟩
    have hh := same bd hz
    subst z
    exact distinct bd h hn (by decide : true ≠ false) hz
  exact ⟨iff_of_false he ha.not_ge,iff_of_false (fun hx => he (image_subset_range _ _ hx)) ha.ne⟩

theorem interior_good (hy : y ∉ bd) (a : Bool) : Good p.r centre (sheet bd a ∘ p.q) := by
  have H (u) (hu : u ∈ ball centre p.r) : u ∈ source (y ∈ bd) p.r :=
    ⟨hu,fun h => (hy h).elim⟩
  apply good_of_onto p.pos
  · rw [Function.comp_apply,p.atCentre]
    intro x hx
    have hi : ∀ z ∈ ball y p.r, z ∉ bd := by
      intro z hz hb
      obtain ⟨u,hu,rfl⟩ := p.onto hz
      exact hy ((p.rim _ hu).mp hb).1
    obtain ⟨z,hz,rfl⟩ := inside_ball bd hi a x hx
    obtain ⟨u,hu,rfl⟩ := p.onto hz
    exact ⟨u,hu.1,rfl⟩
  intro u hu v hv
  rw [Function.comp_apply,Function.comp_apply,(iso bd a).dist_eq]
  exact p.metric _ (H _ hu) _ (H _ hv)

end Patch
end Twins

open Twins in
theorem doubling {Y : Type} [MetricSpace Y] [CompactSpace Y] {bd : Set Y}
    (hb : bd.Nonempty) (h : ∀ y, LocalChart bd y) :
    ∃ Z : Type, ∃ _ : MetricSpace Z, CompactSpace Z ∧ ∃ i : Y → Z, Double bd i := by
  letI : Nonempty bd := hb.to_subtype
  refine ⟨Z bd,inferInstance,compact bd,sheet bd true,iso bd true,?_,
    fun y hy => open_sheet bd (h y) hy true,?_⟩
  · intro t
    obtain ⟨a,y,rfl⟩ := covered bd t
    obtain ⟨p⟩ := patch (h y)
    by_cases hy : y ∈ bd
    · exact ⟨p.r/4,_,_,by linarith [p.pos],p.extended_good hy,
        p.centre_image.trans (together bd hy true a)⟩
    exact ⟨_,_,_,p.pos,p.interior_good hy a,congrArg (sheet bd a) p.atCentre⟩
  intro y hy
  obtain ⟨p⟩ := patch (h y)
  exact ⟨p.r/4,_,_,by linarith [p.pos],p.extended_good hy,p.centre_image,
    fun _ hu => p.extended_sides h hy hu⟩

end CFMPA.Development
