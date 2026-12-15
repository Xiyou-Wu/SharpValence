import Lean_Code.Foundations.Descent.WallStepData
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Affine

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep.Marked
open Set Metric Filter Topology Real LogDisk AffineMap
open scoped Classical

variable {I : Type} {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ}

private theorem unique_hole (hc : Carpet L c r) {z : ℂ} {i j : I}
    (hi : z ∈ ball (c i) (r i)) (hj : z ∈ ball (c j) (r j)) : i = j :=
  by_contra fun ne => Set.disjoint_left.mp (hc.apart ne) hi hj

private theorem finite_large (hc : Carpet L c r) {ε : ℝ} (pos : 0 < ε) :
    {i | ε ≤ r i}.Finite := by
  obtain ⟨net,_,fin,cov⟩ := (isCompact_closedBall (0 : ℂ) (exp L)).finite_cover_balls pos
  have single (z : ℂ) : {i | z ∈ ball (c i) (r i)}.Subsingleton :=
    fun _ hi _ hj => unique_hole hc hi hj
  refine (fin.biUnion (t := fun z => {i | z ∈ ball (c i) (r i)})
    (fun z _ => (single z).finite)).subset ?_
  intro i hi
  have bound : c i ∈ closedBall (0 : ℂ) (exp L) := by
    rw [mem_closedBall,dist_zero_right]
    exact (hc.inside i (mem_ball_self (hc.radii i))).2.le
  obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (cov bound)
  refine mem_iUnion₂.mpr ⟨z,hz,mem_ball.mpr ?_⟩
  rw [dist_comm]
  exact (mem_ball.mp near).trans_le hi

private def project (a : ℂ) (radius : ℝ) (z : ℂ) : ℂ :=
  if z = a then a + (radius : ℂ) else lineMap a z (radius / dist z a)

private theorem project_mem (a : ℂ) {radius : ℝ} (pos : 0 < radius) (z : ℂ) :
    project a radius z ∈ sphere a radius := by
  rw [mem_sphere,project]
  split
  · simp [dist_eq_norm,abs_of_pos pos]
  next ne =>
    have hd := dist_pos.mpr ne
    rw [dist_lineMap_left,Real.norm_of_nonneg (div_pos pos hd).le,dist_comm a z,
      div_mul_cancel₀ _ hd.ne']

private theorem project_near {a z x : ℂ} {radius : ℝ} (pos : 0 < radius)
    (inside : dist z a < radius) (outside : radius ≤ dist x a) :
    dist (project a radius z) x ≤ 2 * dist z x := by
  have gap : dist (project a radius z) z = radius - dist z a := by
    by_cases eq : z = a
    · subst z
      rw [mem_sphere.mp (project_mem a pos a),dist_self,sub_zero]
    have hd := dist_pos.mpr eq
    have le := (one_le_div hd).mpr inside.le
    rw [project,if_neg eq,dist_lineMap_right,Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr le),dist_comm a z,sub_mul,div_mul_cancel₀ _ hd.ne',one_mul]
  have tri := dist_triangle x z a
  rw [dist_comm x z] at tri
  exact (dist_triangle _ z _).trans (by rw [gap]; linarith)

private theorem project_continuous (a : ℂ) (radius : ℝ) :
    ContinuousOn (project a radius) {z | z ≠ a} := by
  have cont : ContinuousOn (fun z => lineMap a z (radius / dist z a)) {z | z ≠ a} :=
    continuousOn_const.lineMap continuousOn_id (continuousOn_const.div
      (continuous_id.dist continuous_const).continuousOn (fun _ ne => dist_ne_zero.mpr ne))
  exact cont.congr fun _ ne => if_neg ne

variable (tr : Marked L M c r b s)

private def cone (i : I) (z : ℂ) : ℂ :=
  lineMap (b i) (tr.map (project (c i) (r i) z)) (dist z (c i) / r i)

private theorem image_dist (i : I) (z : ℂ) :
    dist (b i) (tr.map (project (c i) (r i) z)) = s i := by
  rw [dist_comm]
  exact mem_sphere.mp (tr.circles i (project_mem _ (tr.source.radii i) _))

private theorem cone_dist (i : I) (z : ℂ) :
    dist (tr.cone i z) (b i) = dist z (c i) / r i * s i := by
  rw [cone,dist_lineMap_left,tr.image_dist,Real.norm_of_nonneg
    (div_nonneg dist_nonneg (tr.source.radii i).le)]

private theorem cone_continuous (i : I) : Continuous (tr.cone i) := by
  have scale : Continuous (fun z => dist z (c i) / r i) :=
    (continuous_id.dist continuous_const).div_const _
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases eq : x = c i
  · subst x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have center : tr.cone i (c i) = b i := by simp [cone]
    simp_rw [center,tr.cone_dist]
    have radial : Continuous (fun z => dist z (c i) / r i * s i) := scale.mul continuous_const
    simpa using (radial.continuousAt (x := c i)).tendsto
  have rim := tr.continuous.comp' (project_continuous (c i) (r i))
    (fun z _ => tr.rim_mem i (project_mem _ (tr.source.radii i) z))
  exact (continuousOn_const.lineMap rim scale.continuousOn).continuousAt (eventually_ne_nhds eq)

def fill (z : ℂ) : ℂ :=
  if hole : ∃ i, z ∈ ball (c i) (r i) then tr.cone hole.choose z else tr.map z

private theorem fill_hole {i : I} {z : ℂ} (hz : z ∈ ball (c i) (r i)) :
    tr.fill z = tr.cone i z := by
  have hole : ∃ j, z ∈ ball (c j) (r j) := ⟨i,hz⟩
  rw [fill,dif_pos hole,unique_hole tr.source hole.choose_spec hz]

theorem fill_eq : EqOn tr.fill tr.map (Residue L c r) := by
  intro z hz
  exact dif_neg fun ⟨i,hi⟩ => (hz.2.2 i).not_gt (mem_ball.mp hi)

theorem fill_mapsTo (i : I) : MapsTo tr.fill (ball (c i) (r i)) (ball (b i) (s i)) := by
  intro z hz
  rw [tr.fill_hole hz,mem_ball,tr.cone_dist]
  exact mul_lt_of_lt_one_left (tr.target.radii i)
    ((div_lt_one (tr.source.radii i)).mpr (mem_ball.mp hz))

private theorem near_rims {x : ℂ} (hx : x ∈ Residue L c r) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ z in 𝓝 x, ∀ i, z ∈ ball (c i) (r i) →
      dist (tr.fill z) (tr.map (project (c i) (r i) z)) < ε := by
  have large : ∀ᶠ z in 𝓝 x, ∀ i ∈ {i | ε ≤ s i},
      (1 - dist z (c i) / r i) * s i < ε := by
    apply (eventually_all_finite (finite_large tr.target pos)).mpr
    intro i _
    have cont : Continuous (fun z => (1 - dist z (c i) / r i) * s i) := by fun_prop
    exact cont.continuousAt.eventually (gt_mem_nhds
      ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        ((one_le_div (tr.source.radii i)).mpr (hx.2.2 i))) (tr.target.radii i).le).trans_lt pos))
  filter_upwards [large] with z hz
  intro i hi
  have le := ((div_lt_one (tr.source.radii i)).mpr (mem_ball.mp hi)).le
  rw [tr.fill_hole hi,cone,dist_lineMap_right,tr.image_dist,
    Real.norm_of_nonneg (sub_nonneg.mpr le)]
  rcases le_or_gt ε (s i) with big|small
  · exact hz i big
  exact (mul_le_of_le_one_left (tr.target.radii i).le
    (sub_le_self _ (div_nonneg dist_nonneg (tr.source.radii i).le))).trans_lt small

private theorem residue_or_hole {x : ℂ} (hx : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ exp L) :
    x ∈ Residue L c r ∨ ∃ i, x ∈ ball (c i) (r i) := by
  by_cases hole : ∃ i, x ∈ ball (c i) (r i)
  · exact Or.inr hole
  exact Or.inl ⟨hx.1,hx.2,fun i => le_of_not_gt fun hi => hole ⟨i,hi⟩⟩

theorem fill_continuous : ContinuousOn tr.fill {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp L} := by
  intro x hx
  rcases residue_or_hole (c := c) (r := r) hx with mem|⟨i,hi⟩
  · apply Metric.continuousWithinAt_iff'.mpr
    intro ε pos
    obtain ⟨δ,dp,close⟩ := Metric.continuousWithinAt_iff.mp (tr.continuous x mem)
      (ε / 2) (half_pos pos)
    filter_upwards [self_mem_nhdsWithin,
      (tr.near_rims mem (half_pos pos)).filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos dp))] with z hz rims near
    rw [tr.fill_eq mem]
    have dz := mem_ball.mp near
    rcases residue_or_hole (c := c) (r := r) hz with hz'|⟨i,hi⟩
    · rw [tr.fill_eq hz']
      exact (close hz' (dz.trans (half_lt_self dp))).trans (half_lt_self pos)
    have bound := project_near (tr.source.radii i) (mem_ball.mp hi) (mem.2.2 i)
    have small := close (tr.rim_mem i (project_mem _ (tr.source.radii i) z))
      (bound.trans_lt (by linarith))
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (rims i hi) small).trans_eq
      (add_halves ε))
  have localEq : tr.fill =ᶠ[𝓝 x] tr.cone i := by
    filter_upwards [isOpen_ball.mem_nhds hi] with z hz using tr.fill_hole hz
  exact ((tr.cone_continuous i).continuousAt.congr_of_eventuallyEq localEq).continuousWithinAt

theorem fill_ne_zero (z : ℂ) (hz : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp L) : tr.fill z ≠ 0 := by
  have bound : 1 ≤ ‖tr.fill z‖ := by
    rcases residue_or_hole (c := c) (r := r) hz with mem|⟨i,hi⟩
    · rw [tr.fill_eq mem]
      exact (tr.image mem).1
    exact (tr.target.inside i (tr.fill_mapsTo i hi)).1.le
  exact norm_pos_iff.mp (zero_lt_one.trans_le bound)

private theorem unit_mem (hc : Carpet L c r) {z : ℂ} (hz : ‖z‖ = 1) : z ∈ Residue L c r :=
  ⟨hz.ge,hz.le.trans (one_le_exp_iff.mpr hc.pos.le),
    fun i => le_of_not_gt fun hi => hz.not_gt (hc.inside i hi).1⟩

theorem fill_unit (z : ℂ) (hz : ‖z‖ = 1) : ‖tr.fill z‖ = 1 := by
  have mem := unit_mem tr.source hz
  rw [tr.fill_eq mem]
  exact (tr.sides z mem).1 hz

theorem fill_injOn : InjOn tr.fill {z | ‖z‖ = 1} := by
  intro x hx y hy eq
  have mx := unit_mem tr.source hx
  have my := unit_mem tr.source hy
  rw [tr.fill_eq mx,tr.fill_eq my,tr.map_eq mx,tr.map_eq my] at eq
  exact congrArg Subtype.val (tr.move.injective (Subtype.ext eq))

theorem exists_fill : ∃ f : ℂ → ℂ,
    ContinuousOn f {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp L} ∧
    (∀ z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp L → f z ≠ 0) ∧
    EqOn f tr.map (Residue L c r) ∧
    (∀ z, ‖z‖ = 1 → ‖f z‖ = 1) ∧ InjOn f {z | ‖z‖ = 1} :=
  ⟨tr.fill,tr.fill_continuous,tr.fill_ne_zero,tr.fill_eq,tr.fill_unit,tr.fill_injOn⟩

end CFMP7.Descent.Rigidity.WallStep.Marked
