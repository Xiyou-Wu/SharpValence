import Lean_Code.Foundations.Geometry.Seam

noncomputable section
namespace CFMP7.Frame
open Realization Hyperbolic Spec Real Metric
variable {A B : Realization.Gram} {i : Idx} {σ : Equiv.Perm Idx}
  {h : Ordinary A} {g : Ordinary B}

def place (F : Vec ≃ₗ[ℝ] V4) (x : Body A h) := F (Realization.normalize A x.pt.val)

structure Slice (x : Body A h) (i : Idx) (F : Vec ≃ₗ[ℝ] V4) (r : ℝ) : Prop where
  center : place F x = pole
  distance : ∀ y z : Body A h, cosh (dist y z) = -lorentz (place F y) (place F z)
  onto : Set.BijOn (place F) (ball x r)
    (modelBall (x ∈ trunc A h) r ∩ {z | 0 ≤ F.symm z i})
  bd : ∀ y ∈ ball x r, y ∈ trunc A h ↔ x ∈ trunc A h ∧ place F y 3 = 0

theorem slice_of_face (x : Body A h) (hx : x.pt.val i = 0)
    (hu : ∀ j, x.pt.val j = 0 → j = i)
    (F : Vec ≃ₗ[ℝ] V4) (hF : ∀ u v, lorentz (F u) (F v) = form A u v)
    (hc : place F x = pole)
    (hcut : ∀ j, row A x.pt.val j = 0 → ∀ u, F u 3 = -row A u j) :
    ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → s ≤ r → Slice x i F s := by
  obtain ⟨r,hr,hb,hd,he⟩ := sector_chart x F hF hc hcut
  change Set.BijOn (place F) (ball x r) _ at hb
  have H (y) : cosh (dist y x) = place F y 0 := by
    have hh : cosh (dist y x) = -lorentz (place F y) (place F x) := he _ _
    rw [hh]
    simp [hc,lorentz,pole]
  refine ⟨r,hr,fun s hs hsr => ⟨hc,he,⟨?_,hb.2.1.mono (ball_subset_ball hsr),?_⟩,
    fun y hy => hd y (ball_subset_ball hsr hy)⟩⟩
  · intro y hy
    obtain ⟨⟨a,b,_,c⟩,d⟩ := hb.1 (ball_subset_ball hsr hy)
    exact ⟨⟨a,b,by rw [← H]; exact (Descent.cosh_lt dist_nonneg hs.le).mpr hy,c⟩,d i hx⟩
  · rintro z ⟨⟨a,b,c,d⟩,e⟩
    have Hs : cosh s ≤ cosh r := le_of_not_gt fun hlt =>
      hsr.not_gt ((Descent.cosh_lt hr.le hs.le).mp hlt)
    obtain ⟨y,_,rfl⟩ := hb.2.2 (show z ∈ sector x F r from
      ⟨⟨a,b,c.trans_le Hs,d⟩,fun j hj => by rw [hu j hj]; exact e⟩)
    exact ⟨y, (Descent.cosh_lt dist_nonneg hs.le).mp (by rwa [H]),rfl⟩

/-- No additional marked seam is met in a sufficiently small ball. -/
theorem avoids (x : Body A h) (hu : ∀ j, x.pt.val j = 0 → j = i) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, ∀ j, y.pt.val j = 0 → j = i := by
  apply Metric.eventually_nhds_iff.mp
  apply Filter.eventually_all.mpr
  intro j
  by_cases e : j = i
  · exact Filter.Eventually.of_forall fun _ _ => e
  have hc : Continuous (fun y : Body A h => y.pt.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp (chartHomeomorph A h).symm.continuous)
  have he : x.pt.val j ≠ 0 := fun h => e (hu j h)
  exact ((hc.tendsto x).eventually (isOpen_compl_singleton.mem_nhds he)).mono fun _ hn hz => (hn hz).elim

theorem seam_patch (m : Matches A B i σ) (x : Body A h) (y : Body B g)
    (hx : x.pt.val i = 0) (hy : y.pt.val = move σ x.pt.val)
    (hu : ∀ j, x.pt.val j = 0 → j = i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F G : Vec ≃ₗ[ℝ] V4) (r : ℝ), 0 < r ∧ r ≤ δ ∧ Slice x i F r ∧ Slice y (σ i) G r ∧
      (∀ u ∈ ball x r, ∀ j, u.pt.val j = 0 → j = i) ∧
      (∀ u ∈ ball y r, ∀ j, u.pt.val j = 0 → j = σ i) ∧
      (∀ u : Vec, u i = 0 → G (normalize B (move σ u)) = F (normalize A u)) ∧
      (x ∈ trunc A h ↔ y ∈ trunc B g) ∧
      (∀ z, 0 ≤ F.symm z i ↔ G.symm z (σ i) ≤ 0) ∧
      (place F '' ball x r ∪ place G '' ball y r = modelBall (x ∈ trunc A h) r) := by
  obtain ⟨F,hF,hc,hcut⟩ := centered h x.pt
  obtain ⟨G,hG,ht,a,b,ha,hb,hs⟩ := continuation h g m hF
  have hy0 : y.pt.val (σ i) = 0 := by rw [hy,move_at,hx]
  have hyu : ∀ j, y.pt.val j = 0 → j = σ i := by
    intro j
    obtain ⟨k,rfl⟩ := σ.surjective j
    rw [hy,move_at]
    exact fun hk => congrArg σ (hu _ hk)
  have hc' : place G y = pole := by rw [place,hy,normalized_match m ht _ hx,hc]
  have hcut' : ∀ k, row B y.pt.val k = 0 → ∀ u, G u 3 = -row B u k := by
    rw [hy]
    exact transported_cut m hF hG ht x.pt.property hx hcut
  obtain ⟨s,hsp,hxS⟩ := slice_of_face x hx hu F hF hc hcut
  obtain ⟨t,htp,hyS⟩ := slice_of_face y hy0 hyu G hG hc' hcut'
  obtain ⟨a',ha',H⟩ := avoids x hu
  obtain ⟨b',hb',K⟩ := avoids y hyu
  let r := min (min s t) (min (min a' b') δ)
  have hr : 0 < r := lt_min (lt_min hsp htp) (lt_min (lt_min ha' hb') hδ)
  have X := hxS r hr ((min_le_left _ _).trans (min_le_left _ _))
  have Y := hyS r hr ((min_le_left _ _).trans (min_le_right _ _))
  have he : x ∈ trunc A h ↔ y ∈ trunc B g := by
    constructor
    · rintro ⟨k,hk⟩
      have ne : k ≠ i := by
        intro e
        subst k
        linarith [x.pt.property.strictRow i]
      exact ⟨σ k,by rw [hy,m.row_move hx ne,hk]⟩
    · rintro ⟨j,hj⟩
      obtain ⟨k,rfl⟩ := σ.surjective j
      have ne : k ≠ i := by
        intro e
        subst k
        linarith [y.pt.property.strictRow (σ i)]
      rw [hy,m.row_move hx ne] at hj
      exact ⟨k,hj⟩
  have opp (z) : 0 ≤ F.symm z i ↔ G.symm z (σ i) ≤ 0 := by
    rw [← mul_nonneg_iff_of_pos_left ha,hs,neg_mul,neg_nonneg]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hb, mul_nonpos_of_nonneg_of_nonpos hb.le⟩
  refine ⟨F,G,r,hr,(min_le_right _ _).trans (min_le_right _ _),X,Y,
    fun u hu => H u (ball_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) hu),
    fun u hu => K u (ball_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) hu),
    normalized_match m ht,he,opp,?_⟩
  rw [X.onto.image_eq,Y.onto.image_eq,← he]
  ext z
  simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq,opp]
  exact ⟨fun h => h.elim And.left And.left,fun h => (le_total _ _).imp (And.intro h) (And.intro h)⟩

end CFMP7.Frame
