import Lean_Code.Proofs.Local.TwinPatch

/-! R2 §3. Distances in a doubled boundary chart. On a quarter-radius
ball the minimizing crossing of the equator is still in the original chart.
Crossings via any other part of the boundary are too long. -/
noncomputable section
namespace CFMPA.Development.Twins
open CFMP7.Spec CFMP7.Descent.Rigidity Metric Set Real

variable {Y : Type} [MetricSpace Y] {bd : Set Y} {y : Y}
namespace Patch
variable (p : Patch bd y)

theorem basic : centre ∈ source (y ∈ bd) p.r := ⟨mem_ball_self p.pos,fun _ => le_rfl⟩

theorem radial_metric {u : Model} (hu : u ∈ source (y ∈ bd) p.r) :
    dist (p.q u) y = dist u centre := by
  simpa only [p.atCentre] using p.metric _ hu _ p.basic

theorem lift {z : Y} (hz : z ∈ ball y p.r) :
    ∃ u ∈ source (y ∈ bd) p.r, p.q u = z ∧ dist u centre = dist z y := by
  obtain ⟨u,hu,rfl⟩ := p.onto hz
  exact ⟨u,hu,rfl,(p.radial_metric hu).symm⟩

theorem small {u : Model} (hu : u ∈ ball centre (p.r/4)) (ha : 0 ≤ axis u) :
    u ∈ source (y ∈ bd) p.r :=
  ⟨ball_subset_ball (by linarith [p.pos] : p.r/4 ≤ p.r) hu,fun _ => ha⟩

theorem via_rim {z : Model} (hz : z ∈ ball centre p.r) (ez : axis z = 0)
    (hy : y ∈ bd) : p.q z ∈ bd :=
  (p.rim _ ⟨hz,fun _ => ez.ge⟩).mpr ⟨hy,ez⟩

variable [Nonempty bd]

def extend (u : Model) : Z bd := if 0 ≤ axis u then sheet bd true (p.q u)
  else sheet bd false (p.q (flip u))

theorem above {u : Model} (hu : 0 ≤ axis u) :
    p.extend u = sheet bd true (p.q u) := if_pos hu

theorem below {u : Model} (hu : axis u < 0) :
    p.extend u = sheet bd false (p.q (flip u)) := if_neg hu.not_ge

theorem centre_image : p.extend centre = sheet bd true y := by
  rw [p.above (show 0 ≤ axis centre from le_rfl),p.atCentre]

theorem dist_cross (hy : y ∈ bd) {u v : Model} (hu : u ∈ ball centre (p.r/4))
    (hv : v ∈ ball centre (p.r/4)) (au : 0 ≤ axis u) (av : axis v < 0) :
    dist (p.extend u) (p.extend v) = dist u v := by
  have us := p.small hu au
  have vs := p.small (flip_ball hv) (show 0 ≤ axis (flip v) by rw [flip_axis]; linarith)
  have he {z : Model} (hz : z ∈ ball centre p.r) (ez : axis z = 0) :
      dist (p.q u) (p.q z) = dist u z ∧ dist (p.q (flip v)) (p.q z) = dist v z := by
    have zs : z ∈ source (y ∈ bd) p.r := ⟨hz,fun _ => ez.ge⟩
    exact ⟨p.metric _ us _ zs,(p.metric _ vs _ zs).trans
      (by simpa only [flip_fixed ez] using flip_iso v z)⟩
  have huv := (dist_triangle_right u v centre).trans_lt (add_lt_add (mem_ball.mp hu) (mem_ball.mp hv))
  rw [p.above au,p.below av]
  apply le_antisymm
  · obtain ⟨z,ez,hz⟩ := equator au av.le
    have hzr : z ∈ ball centre p.r := by
      rw [mem_ball]
      linarith only [hz,huv,dist_triangle_left z centre u,dist_comm u z,mem_ball.mp hu,
        p.pos,dist_nonneg (x:=v) (y:=z)]
    have hb := p.via_rim hzr ez hy
    refine (dist_triangle_right _ _ (sheet bd true (p.q z))).trans_eq ?_
    rw [(iso bd true).dist_eq,together bd hb true false,(iso bd false).dist_eq,
      (he hzr ez).1,(he hzr ez).2,hz]
  apply lower bd (by decide)
  intro x hx
  by_cases hr : x ∈ ball y p.r
  · obtain ⟨z,hz,rfl,_⟩ := p.lift hr
    have ez := ((p.rim _ hz).mp hx).2
    rw [(he hz.1 ez).1,(he hz.1 ez).2]
    exact dist_triangle_right _ _ _
  rw [mem_ball,not_lt] at hr
  have H := dist_triangle_left x y (p.q u)
  rw [p.radial_metric us] at H
  linarith only [huv,hr,H,mem_ball.mp hu,p.pos,dist_nonneg (x:=p.q (flip v)) (y:=x)]

theorem extended_metric (hy : y ∈ bd) {u v : Model} (hu : u ∈ ball centre (p.r/4))
    (hv : v ∈ ball centre (p.r/4)) : dist (p.extend u) (p.extend v) = dist u v := by
  rcases le_or_gt 0 (axis u) with au|au <;> rcases le_or_gt 0 (axis v) with av|av
  · rw [p.above au,p.above av,(iso bd true).dist_eq,p.metric _ (p.small hu au) _ (p.small hv av)]
  · exact p.dist_cross hy hu hv au av
  · rw [dist_comm,dist_comm u v]; exact p.dist_cross hy hv hu av au
  rw [p.below au,p.below av,(iso bd false).dist_eq]
  exact (p.metric _ (p.small (flip_ball hu) (by rw [flip_axis];linarith)) _
    (p.small (flip_ball hv) (by rw [flip_axis];linarith))).trans (flip_iso u v)

theorem extended_onto (hy : y ∈ bd) :
    SurjOn p.extend (ball centre (p.r/4)) (ball (sheet bd true y) (p.r/4)) := by
  intro x hx
  obtain ⟨b,z,rfl⟩ := covered bd x
  rw [together bd hy true b,mem_ball,(iso bd b).dist_eq] at hx
  obtain ⟨u,hu,rfl,hd⟩ := p.lift (mem_ball.mpr (by linarith [p.pos] : dist z y < p.r))
  have hr : u ∈ ball centre (p.r/4) := mem_ball.mpr (hd.trans_lt hx)
  cases b with
  | true => exact ⟨u,hr,p.above (hu.2 hy)⟩
  | false =>
    rcases (hu.2 hy).eq_or_lt with he|he
    · exact ⟨u,hr,(p.above he.le).trans (together bd (p.via_rim hu.1 he.symm hy) _ _)⟩
    exact ⟨flip u,flip_ball hr,by rw [p.below (by rw [flip_axis];linarith),flip_flip]⟩

end Patch
end CFMPA.Development.Twins
