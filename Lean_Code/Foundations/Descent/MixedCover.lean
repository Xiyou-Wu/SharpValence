import Lean_Code.Foundations.Descent.WallStepMap
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Set Metric MeasureTheory Filter Topology

namespace MixedCover

private theorem net {X : Type} [MetricSpace X] [CompactSpace X] (S : Set X)
    {δ : ℝ} (pos : 0 < δ) : ∃ centers : Finset X, (∀ x ∈ centers, x ∈ S) ∧
      (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → δ ≤ dist x y) ∧
      ∀ y ∈ S, ∃ x ∈ centers, dist x y ≤ 2 * δ := by
  classical
  obtain ⟨cover,sub,fin,cov⟩ := exists_finite_cover_balls_of_isCompact_closure
    (s := S) isClosed_closure.isCompact pos
  let family := {t : Set X | t ⊆ cover ∧ t.Pairwise fun x y => δ ≤ dist x y}
  have finite : family.Finite := fin.powerset.subset fun _ ht => ht.1
  obtain ⟨t,⟨tc,sep⟩,maximal⟩ := finite.exists_maximal ⟨∅,empty_subset _,pairwise_empty _⟩
  have ft := fin.subset tc
  refine ⟨ft.toFinset,?_⟩
  simp only [ft.mem_toFinset]
  refine ⟨fun _ hx => sub (tc hx),fun _ hx _ hy => sep hx hy,?_⟩
  intro y hy
  obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (cov hy)
  have hit : ∃ x ∈ t, dist x z < δ := by
    by_contra! far
    have added : insert z t ∈ family :=
      ⟨insert_subset hz tc,sep.insert fun x hx _ => ⟨by rw [dist_comm]; exact far x hx,far x hx⟩⟩
    have inside : z ∈ t := maximal added (subset_insert _ _) (mem_insert _ _)
    exact (far z inside).not_gt (by simpa using pos)
  obtain ⟨x,hx,hxz⟩ := hit
  refine ⟨x,hx,(dist_triangle x z y).trans ?_⟩
  rw [dist_comm z y,two_mul]
  exact add_le_add hxz.le (mem_ball.mp near).le

private theorem packing {K : Set ℂ} (compact : IsCompact K) (null : volume K = 0)
    {D ε : ℝ} (scale : 0 < D) (pos : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {I : Type} (centers : Finset I) (point : I → K) (rad : I → ℝ),
      (∀ x, 0 ≤ rad x) → (∀ x, rad x ≤ ρ) →
      (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → rad x ≤ D * dist (point x) (point y)) →
      ∑ x ∈ centers, rad x ^ 2 ≤ ε := by
  let area := volume.real (ball (0 : ℂ) 1)
  have area_pos : 0 < area := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have factor : 0 < 2 * D := by positivity
  obtain ⟨U,sub,op,small⟩ := K.exists_isOpen_lt_of_lt (μ := volume)
    (ENNReal.ofReal (ε / (2 * D) ^ 2 * area)) (by rw [null]; positivity)
  obtain ⟨η,hη,thick⟩ := compact.exists_thickening_subset_open op sub
  refine ⟨η * (2 * D),by positivity,?_⟩
  intro I centers point rad nonneg bound sep
  let balls (x : I) := ball (point x).val (rad x / (2 * D))
  have dis : (centers : Set I).PairwiseDisjoint balls := by
    intro x hx y hy ne
    apply ball_disjoint_ball
    change rad x / (2 * D) + rad y / (2 * D) ≤ dist (point x) (point y)
    have rev := sep y hy x hx ne.symm
    rw [dist_comm] at rev
    rw [← add_div,div_le_iff₀ factor]
    linarith [sep x hx y hy ne]
  have incl : (⋃ x ∈ centers, balls x) ⊆ U := by
    refine iUnion₂_subset fun x _ => ?_
    exact (ball_subset_ball ((div_le_iff₀ factor).mpr (bound x))).trans
      ((ball_subset_thickening (point x).property η).trans thick)
  have finite := (small.trans_le le_top).ne
  have vol (x : I) : volume.real (balls x) = rad x ^ 2 / (2 * D) ^ 2 * area := by
    unfold balls
    rw [Measure.real,Measure.addHaar_ball volume _ (div_nonneg (nonneg x) factor.le),
      Complex.finrank_real_complex,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),div_pow]
    rfl
  have total := (measureReal_mono incl finite).trans
    ((ENNReal.toReal_le_toReal finite ENNReal.ofReal_ne_top).mpr small.le)
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),ENNReal.toReal_ofReal (by positivity)] at total
  simp_rw [vol] at total
  rw [← Finset.sum_mul,← Finset.sum_div] at total
  exact (div_le_div_iff_of_pos_right (sq_pos_of_pos factor)).mp
    ((mul_le_mul_iff_left₀ area_pos).mp total)

private theorem null_of_covers {I : Type} (g : I → ℝ × ℝ) (S : Set I)
    (covers : ∀ ε : ℝ, 0 < ε → ∃ (centers : Finset I) (rad : I → ℝ),
      (∀ x, 0 ≤ rad x) ∧ (∀ y ∈ S, ∃ x ∈ centers, dist (g x) (g y) ≤ rad x) ∧
      ∑ x ∈ centers, rad x ^ 2 ≤ ε) : volume (g '' S) = 0 := by
  apply le_antisymm _ (zero_le _)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos _
  have eps : (0 : ℝ) < ε := by exact_mod_cast pos
  let area := volume (ball (0 : ℝ × ℝ) 1)
  let cap := area.toReal + 1
  have big : 0 < cap := by unfold cap; positivity
  have le : area ≤ ENNReal.ofReal cap := by
    have fin : area ≠ ⊤ := measure_ball_lt_top.ne
    exact (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal (by unfold cap; linarith))
  obtain ⟨centers,rad,nonneg,cov,total⟩ := covers (ε / cap) (div_pos eps big)
  have sub : g '' S ⊆ ⋃ x ∈ centers, closedBall (g x) (rad x) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,near⟩ := cov y hy
    exact mem_iUnion₂.mpr ⟨x,hx,mem_closedBall.mpr ((dist_comm _ _).trans_le near)⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le centers _).trans ?_)
  have dim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have vol (x : I) : volume (closedBall (g x) (rad x)) = ENNReal.ofReal (rad x ^ 2) * area := by
    rw [Measure.addHaar_closedBall volume _ (nonneg x),dim]
  simp_rw [vol]
  rw [← Finset.sum_mul,zero_add,← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => sq_nonneg (rad x))]
  refine (mul_le_mul_of_nonneg_left le (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ => sq_nonneg (rad x))]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ big).mp total)

private theorem uniform_null {E F : Set ℂ} {move : E ≃ₜ F} (control : Controlled move)
    (src : IsCompact E) (dst : IsCompact F) (nullE : volume E = 0) (nullF : volume F = 0)
    (S : Set E) (g : E → ℝ × ℝ) {C τ : ℝ} (pos : 0 < C) (scale : 0 < τ)
    (bound : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ τ →
      dist (g x) (g y) ≤ C * (dist x y + dist (move x) (move y))) : volume (g '' S) = 0 := by
  letI : CompactSpace E := isCompact_iff_compactSpace.mp src
  obtain ⟨D,hD,compare⟩ := control 2 two_pos
  apply null_of_covers
  intro ε eps
  let budget := ε / (4 * C ^ 2)
  have small : 0 < budget := by unfold budget; positivity
  obtain ⟨ρ,hρ,packE⟩ := packing src nullE two_pos small
  obtain ⟨σ,hσ,packF⟩ := packing dst nullF hD small
  obtain ⟨η,hη,modulus⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous move.continuous) σ hσ
  let δ := min τ (min ρ η) / 2
  have hd : 0 < δ := by unfold δ; positivity
  have size : 2 * δ ≤ min τ (min ρ η) := by unfold δ; linarith
  obtain ⟨ht,hρ',hη'⟩ := (show 2 * δ ≤ τ ∧ 2 * δ ≤ ρ ∧ 2 * δ ≤ η by
    simpa only [le_min_iff] using size)
  obtain ⟨centers,inside,sep,cov⟩ := net S hd
  have farthest (x : E) : ∃ z : E, dist x z ≤ 2 * δ ∧ ∀ y : E, dist x y ≤ 2 * δ →
      dist (move x) (move y) ≤ dist (move x) (move z) := by
    have cont : Continuous (fun y => dist (move x) (move y)) := continuous_const.dist move.continuous
    obtain ⟨z,hz,maximal⟩ := (isCompact_closedBall x (2 * δ)).exists_isMaxOn
      ⟨x,mem_closedBall_self (by positivity)⟩ cont.continuousOn
    refine ⟨z,(dist_comm _ _).trans_le (mem_closedBall.mp hz),fun y hy => ?_⟩
    exact maximal (mem_closedBall.mpr ((dist_comm _ _).trans_le hy))
  choose far near maxDist using farthest
  let rad (x : E) := dist (move x) (move (far x))
  have source : ∑ _x ∈ centers, (2 * δ) ^ 2 ≤ budget := by
    refine packE centers id (fun _ => 2 * δ) (fun _ => by positivity) (fun _ => hρ') ?_
    intro x hx y hy ne
    exact mul_le_mul_of_nonneg_left (sep x hx y hy ne) two_pos.le
  have target : ∑ x ∈ centers, rad x ^ 2 ≤ budget := by
    refine packF centers move rad (fun _ => dist_nonneg) (fun x => modulus ((near x).trans hη')) ?_
    intro x hx y hy ne
    exact compare x (far x) y ((near x).trans
      (mul_le_mul_of_nonneg_left (sep x hx y hy ne) two_pos.le))
  refine ⟨centers,fun x => C * (2 * δ + rad x),fun x => mul_nonneg pos.le
    (add_nonneg (by positivity) dist_nonneg),?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := cov y hy
    exact ⟨x,hx,(bound x (inside x hx) y hy (hxy.trans ht)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hxy (maxDist x y hxy)) pos.le)⟩
  calc
    ∑ x ∈ centers, (C * (2 * δ + rad x)) ^ 2
        ≤ ∑ x ∈ centers, 2 * C ^ 2 * ((2 * δ) ^ 2 + rad x ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [mul_pow,mul_comm 2 (C ^ 2),mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * δ - rad x)]) (sq_nonneg C)
    _ ≤ 2 * C ^ 2 * (budget + budget) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (add_le_add source target) (by positivity)
    _ = ε := by unfold budget; field_simp; ring

end MixedCover

variable {E F : Set ℂ} {move : E ≃ₜ F}

theorem Controlled.mixed_image_null (control : Controlled move)
    (src : IsCompact E) (dst : IsCompact F) (nullE : volume E = 0) (nullF : volume F = 0)
    (S : Set E) (a b : E → ℝ) (bounds : ∀ x ∈ S, ∃ C : ℝ, ∀ᶠ y in 𝓝[S] x,
      |a x - a y| ≤ C * dist x.val y.val ∧
      |b x - b y| ≤ C * (dist x.val y.val + dist (move x).val (move y).val)) :
    volume ((fun x => (a x,b x)) '' S) = 0 := by
  let g (x : E) := (a x,b x)
  let piece (n m : ℕ) := {x ∈ S | ∀ y ∈ S, dist x y ≤ 1 / (m + 1 : ℝ) →
    dist (g x) (g y) ≤ (n + 1 : ℝ) * (dist x y + dist (move x) (move y))}
  have sub : g '' S ⊆ ⋃ n, ⋃ m, g '' piece n m := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨C,hC⟩ := bounds x hx
    obtain ⟨δ,pos,near⟩ := Metric.mem_nhdsWithin_iff.mp hC
    obtain ⟨n,hn⟩ := exists_nat_gt C
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt pos
    refine mem_iUnion₂.mpr ⟨n,m,x,⟨hx,?_⟩,rfl⟩
    intro y hy close
    obtain ⟨ha,hb⟩ := near (show y ∈ ball x δ ∩ S from
      ⟨mem_ball.mpr ((dist_comm _ _).trans_lt (close.trans_lt hm)),hy⟩)
    have le : C ≤ (n + 1 : ℝ) := by linarith
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    refine max_le (ha.trans ?_) (hb.trans ?_)
    · exact mul_le_mul le (le_add_of_nonneg_right dist_nonneg) dist_nonneg (by positivity)
    · exact mul_le_mul_of_nonneg_right le (add_nonneg dist_nonneg dist_nonneg)
  refine measure_mono_null sub (measure_iUnion_null fun n => measure_iUnion_null fun m => ?_)
  exact MixedCover.uniform_null control src dst nullE nullF (piece n m) g
    (C := n + 1) (τ := 1 / (m + 1 : ℝ)) (by positivity) (by positivity)
    (fun _ hx y hy => hx.2 y hy.1)

theorem Controlled.mixed_range_null (control : Controlled move)
    (src : IsCompact E) (dst : IsCompact F) (nullE : volume E = 0) (nullF : volume F = 0)
    (a b : E → ℝ) (bounds : ∀ x : E, ∃ C : ℝ, ∀ᶠ y in 𝓝 x,
      |a x - a y| ≤ C * dist x.val y.val ∧
      |b x - b y| ≤ C * (dist x.val y.val + dist (move x).val (move y).val)) :
    volume (Set.range fun x => (a x,b x)) = 0 := by
  rw [← image_univ]
  apply control.mixed_image_null src dst nullE nullF
  intro x _
  rw [nhdsWithin_univ]
  exact bounds x

end CFMP7.Descent.Rigidity.WallStep
