import Lean_Code.Foundations.Geometry.EdgeCenter

noncomputable section
namespace CFMP7.Frame.Edge
open Realization Hyperbolic Spec Real Metric Filter
variable {A : Realization.Gram} {h : Ordinary A} {R : V4 ≃ₗ[ℝ] V4}

theorem axis_zeros {τ : Equiv.Perm Idx} {x : Vec} (hx : Block A x) (e : axis τ x) :
    ∀ i, x i = 0 ↔ i = τ 2 ∨ i = τ 3 := by
  intro i
  constructor
  · intro hi
    obtain ⟨k,rfl⟩ := τ.surjective i
    have H (j l : Idx) (hj : x (τ j) = 0) (hh : ∀ t, t = j ∨ t = l ∨ t = 2 ∨ t = 3) : False := by
      obtain ⟨w,ne,hw⟩ := hx.another (τ l)
      obtain ⟨t,rfl⟩ := τ.surjective w
      rcases hh t with rfl|rfl|rfl|rfl
      · exact hw.ne' hj
      · exact ne rfl
      · exact hw.ne' e.1
      · exact hw.ne' e.2
    fin_cases k
    · exact (H 0 1 hi (by decide)).elim
    · exact (H 1 0 hi (by decide)).elim
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact e.1
    · exact e.2

def chart (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ) (R : V4 ≃ₗ[ℝ] V4) :=
  (radial h τ α).trans R

theorem chart_form (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ) (hr : Axial R)
    (u v : Vec) : lorentz (chart h τ α R u) (chart h τ α R v) = form A u v :=
  (hr.iso _ _).trans (radial_form h τ α _ _)

theorem chart_walls (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ) (hr : Axial R) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : Vec,
      cross α (chart h τ α R x) = b * x (τ 3) ∧
      cross (α + width A τ) (chart h τ α R x) = -(a * x (τ 2)) := by
  obtain ⟨a,b,ha,hb,H⟩ := walls h τ α
  refine ⟨a,b,ha,hb,fun x => ?_⟩
  simp only [chart,LinearEquiv.trans_apply,cross,hr.fst,hr.snd]
  exact H x

theorem wedge_eq (x : Body A h) (τ : Equiv.Perm Idx) (α : ℝ)
    (hx : axis τ x.pt.val) (hr : Axial R) (r : ℝ) :
    sector x (chart h τ α R) r = modelBall (x ∈ trunc A h) r ∩ wedge α (α+width A τ) := by
  obtain ⟨a,b,ha,hb,H⟩ := chart_walls h τ α hr
  ext z
  let F := chart h τ α R
  obtain ⟨y,rfl⟩ := F.surjective z
  change _ ∧ (∀ i, _ → 0 ≤ F.symm (F y) i) ↔ _ ∧ 0 ≤ cross α (F y) ∧ cross _ (F y) ≤ 0
  rw [F.symm_apply_apply,show F = _ from rfl,(H y).1,(H y).2,neg_nonpos,
    mul_nonneg_iff_of_pos_left hb,mul_nonneg_iff_of_pos_left ha]
  refine and_congr_right fun _ => ⟨fun h => ⟨h _ hx.2,h _ hx.1⟩,fun h i hi => ?_⟩
  rcases (axis_zeros x.pt.property hx _).mp hi with rfl|rfl
  · exact h.2
  · exact h.1

theorem avoids (x : Body A h) {τ : Equiv.Perm Idx} (hx : axis τ x.pt.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, ∀ j, y.pt.val j = 0 → j = τ 2 ∨ j = τ 3 := by
  apply Metric.eventually_nhds_iff.mp
  apply Filter.eventually_all.mpr
  intro j
  by_cases e : j = τ 2 ∨ j = τ 3
  · exact Filter.Eventually.of_forall fun _ _ => e
  have hc : Continuous (fun y : Body A h => y.pt.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp (chartHomeomorph A h).symm.continuous)
  have he : x.pt.val j ≠ 0 := mt (axis_zeros x.pt.property hx _).mp e
  exact ((hc.tendsto x).eventually (isOpen_compl_singleton.mem_nhds he)).mono fun _ hn hz => (hn hz).elim

structure Slice (x : Body A h) (τ : Equiv.Perm Idx) (α : ℝ)
    (R : V4 ≃ₗ[ℝ] V4) (r : ℝ) : Prop where
  center : place (chart h τ α R) x = pole
  distance : ∀ y z : Body A h, cosh (dist y z) =
    -lorentz (place (chart h τ α R) y) (place (chart h τ α R) z)
  onto : Set.BijOn (place (chart h τ α R)) (ball x r)
    (modelBall (x ∈ trunc A h) r ∩ wedge α (α + width A τ))
  bd : ∀ y ∈ ball x r, y ∈ trunc A h ↔ x ∈ trunc A h ∧ place (chart h τ α R) y 3 = 0
  faces : ∀ y ∈ ball x r, ∀ j, y.pt.val j = 0 → j = τ 2 ∨ j = τ 3

theorem slice (x : Body A h) (τ : Equiv.Perm Idx) (α : ℝ) (hr : Axial R)
    (hx : axis τ x.pt.val)
    (hc : place (chart h τ α R) x = pole)
    (hcut : ∀ j, row A x.pt.val j = 0 → ∀ u, chart h τ α R u 3 = -row A u j) :
    ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → s ≤ r → Slice x τ α R s := by
  let F := chart h τ α R
  obtain ⟨r,hp,hb,hd,he⟩ := sector_chart x F (chart_form h τ α hr) hc hcut
  obtain ⟨t,ht,htx⟩ := avoids x hx
  change Set.BijOn (place F) (ball x r) _ at hb
  rw [wedge_eq x τ α hx hr] at hb
  have H (y) : cosh (dist y x) = place F y 0 := by
    have hh : cosh (dist y x) = -lorentz (place F y) (place F x) := he _ _
    change place F x = pole at hc
    rw [hh]
    simp [hc,lorentz,pole]
  refine ⟨min r t,lt_min hp ht,fun s hs hsr => ?_⟩
  have h1 := hsr.trans (min_le_left r t)
  have h2 := hsr.trans (min_le_right r t)
  refine ⟨hc,he,⟨?_,hb.2.1.mono (ball_subset_ball h1),?_⟩,
    fun y hy => hd y (ball_subset_ball h1 hy),fun y hy => htx y (ball_subset_ball h2 hy)⟩
  · intro y hy
    obtain ⟨⟨a,b,_,c⟩,d⟩ := hb.1 (ball_subset_ball h1 hy)
    exact ⟨⟨a,b,by rw [← H]; exact (Descent.cosh_lt dist_nonneg hs.le).mpr hy,c⟩,d⟩
  · rintro z ⟨⟨a,b,c,d⟩,e⟩
    have Hs : cosh s ≤ cosh r := le_of_not_gt fun hlt =>
      h1.not_gt ((Descent.cosh_lt hp.le hs.le).mp hlt)
    obtain ⟨y,_,rfl⟩ := hb.2.2 (show z ∈ modelBall (x ∈ trunc A h) r ∩ wedge α (α+width A τ) from
      ⟨⟨a,b,c.trans_le Hs,d⟩,e⟩)
    exact ⟨y, (Descent.cosh_lt dist_nonneg hs.le).mp (by rwa [H]),rfl⟩

end CFMP7.Frame.Edge
