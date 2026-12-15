import Lean_Code.Foundations.Descent.WallStepCarpet
import Lean_Code.Foundations.Descent.WallStepVisual

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Spec Real Set Metric Filter Topology MeasureTheory LogDisk

variable {I J : Type} {K : Set H} {d : H → H → ℝ} {f : H → H} {L : ℝ}

theorem boundary_homeo (hd : Distance d) (conv : Convex ℝ (klein '' K)) {base : H} (inside : base ∈ K)
    (onto : f '' K = K) (hL : 1 ≤ L) (bounds : LipschitzBounds d K f L) :
    ∃ ext : ideal K ≃ₜ ideal K, ExtendsTo K f ext ∧
      ∀ u v, lorentz u u = 1 → lorentz v v = 1 → plane u ⊆ K → f '' plane u = plane v →
      ∀ w : ideal K, lorentz (light w.val) u = 0 ↔ lorentz (light (ext w).val) v = 0 := by
  obtain ⟨ext,he,marks⟩ := boundary_map hd conv onto hL bounds
  have continuous : Continuous ext := by
    apply Metric.continuous_iff.mpr
    intro a eps pos
    obtain ⟨delta,dp,modulus⟩ := klein_uniform hd conv inside hL bounds (eps/2) (half_pos pos)
    refine ⟨delta,dp,fun b near => ?_⟩
    obtain ⟨x,hx,tx⟩ := approx_ideal a.property
    obtain ⟨y,hy,ty⟩ := approx_ideal b.property
    apply lt_of_le_of_lt _ (half_lt_self pos)
    refine le_of_tendsto ((he b y hy ty).dist (he a x hx tx)) ?_
    filter_upwards [(ty.dist tx).eventually (eventually_lt_nhds near)] with i hi
    exact (modulus _ (hy i) _ (hx i) hi).le
  letI : CompactSpace (ideal K) := isCompact_iff_compactSpace.mp (compact_ideal K)
  exact ⟨continuous.homeoOfEquivCompactToT2,he,marks⟩

def Controlled {source target : Set ℂ} (move : source ≃ₜ target) : Prop :=
  ∀ factor : ℝ, 0 < factor → ∃ cap : ℝ, 0 < cap ∧ ∀ x y z : source,
    dist x.val y.val ≤ factor * dist x.val z.val →
    dist (move x).val (move y).val ≤ cap * dist (move x).val (move z).val

structure Transport (L M : ℝ) (c : I → ℂ) (r : I → ℝ) (b : J → ℂ) (s : J → ℝ) where
  source : Carpet L c r
  target : Carpet M b s
  source_null : volume (Residue L c r) = 0
  target_null : volume (Residue M b s) = 0
  move : Residue L c r ≃ₜ Residue M b s
  ends : ∀ z, (‖z.val‖ = 1 ↔ ‖(move z).val‖ = 1) ∧ (‖z.val‖ = exp L ↔ ‖(move z).val‖ = exp M)
  control : Controlled move

def Transport.Matches {L M : ℝ} {c : I → ℂ} {r : I → ℝ} {b : J → ℂ} {s : J → ℝ}
    (tr : Transport L M c r b s) (i : I) (j : J) :=
  ∀ z, z.val ∈ sphere (c i) (r i) ↔ (tr.move z).val ∈ sphere (b j) (s j)

namespace Chart
variable {n : I → V4} {p : Fin 2 → I} {m : J → V4} {q : Fin 2 → J}
    (src : Chart K n p) (dst : Chart K m q)

abbrev trace := Residue src.height src.center src.rad

theorem compact : IsCompact src.trace := by
  have eq : src.trace = src.sky ⁻¹' ideal K := Set.ext fun z => (src.trace_iff z).symm
  apply (isCompact_closedBall (0:ℂ) (exp src.height)).of_isClosed_subset
  · rw [eq]; exact (compact_ideal K).isClosed.preimage src.sky_cont
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact hz.2.1

def equiv : src.trace ≃ ideal K where
  toFun z := ⟨src.sky z.val,(src.trace_iff _).mpr z.property⟩
  invFun w := ⟨src.proj w.val,(src.trace_iff _).mp (by
    rw [src.sky_proj w.property.2 ((src.walls.test w.property.2).mp w.property (p 1))]
    exact w.property)⟩
  left_inv z := Subtype.ext (src.proj_sky z.val)
  right_inv w := Subtype.ext (src.sky_proj w.property.2 ((src.walls.test w.property.2).mp w.property (p 1)))

def homeo : src.trace ≃ₜ ideal K := by
  letI : CompactSpace src.trace := isCompact_iff_compactSpace.mp src.compact
  have cont : Continuous src.equiv := Continuous.subtype_mk (src.sky_cont.comp continuous_subtype_val) _
  exact cont.homeoOfEquivCompactToT2

def transfer (ext : ideal K ≃ₜ ideal K) : src.trace ≃ₜ dst.trace :=
  (src.homeo.trans ext).trans dst.homeo.symm

theorem conjugate (ext : ideal K ≃ₜ ideal K) (z : src.trace) :
    dst.homeo (src.transfer dst ext z) = ext (src.homeo z) := by simp [transfer]

theorem sky_transfer (ext : ideal K ≃ₜ ideal K) (z : src.trace) :
    dst.sky (src.transfer dst ext z).val = (ext (src.homeo z)).val :=
  congrArg Subtype.val (src.conjugate dst ext z)

theorem marks {ext : ideal K ≃ₜ ideal K} {i : I} {j : J}
    (mark : ∀ w : ideal K, lorentz (light w.val) (n i) = 0 ↔ lorentz (light (ext w).val) (m j) = 0)
    (z : src.trace) : lorentz (light (src.sky z.val)) (n i) = 0 ↔
      lorentz (light (dst.sky (src.transfer dst ext z).val)) (m j) = 0 := by
  rw [src.sky_transfer]
  exact mark (src.homeo z)

theorem ends {ext : ideal K ≃ₜ ideal K} (mark : ∀ i, ∀ w : ideal K,
    lorentz (light w.val) (n (p i)) = 0 ↔ lorentz (light (ext w).val) (m (q i)) = 0)
    (z : src.trace) : (‖z.val‖ = 1 ↔ ‖(src.transfer dst ext z).val‖ = 1) ∧
      (‖z.val‖ = exp src.height ↔ ‖(src.transfer dst ext z).val‖ = exp dst.height) := by
  rw [src.inner,dst.inner,src.outer,dst.outer]
  exact ⟨src.marks dst (mark 0) z,src.marks dst (mark 1) z⟩

theorem holes {ext : ideal K ≃ₜ ideal K} {i : Other p} {j : Other q}
    (mark : ∀ w : ideal K, lorentz (light w.val) (n i.val) = 0 ↔
      lorentz (light (ext w).val) (m j.val) = 0) (z : src.trace) :
    z.val ∈ sphere (src.center i) (src.rad i) ↔
      (src.transfer dst ext z).val ∈ sphere (dst.center j) (dst.rad j) := by
  rw [mem_sphere,mem_sphere,src.rim,dst.rim]
  exact src.marks dst mark z

theorem comparable : ∃ k : ℝ, 0 < k ∧ ∀ z w : src.trace,
    chordSq (src.homeo z).val (src.homeo w).val ≤ k * dist z.val w.val ^ 2 ∧
    dist z.val w.val ^ 2 ≤ k * chordSq (src.homeo z).val (src.homeo w).val := by
  have cont : Continuous src.mass := (continuous_apply 0).comp src.lift_cont
  have nonempty : src.trace.Nonempty := ⟨1,src.circle 1 _ ((src.inner 1).mp norm_one)⟩
  obtain ⟨low,_,lo⟩ := src.compact.exists_isMinOn nonempty cont.continuousOn
  obtain ⟨high,_,hi⟩ := src.compact.exists_isMaxOn nonempty cont.continuousOn
  have pos := src.mass_pos low
  refine ⟨max (4 / src.mass low ^ 2) (src.mass high ^ 2),lt_max_of_lt_left (by positivity),?_⟩
  intro z w
  let gap := chordSq (src.sky z.val) (src.sky w.val)
  have hg : 0 ≤ gap := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eq : src.mass z.val * src.mass w.val * gap = 4 * dist z.val w.val ^ 2 := src.scaled_chord _ _
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    change gap ≤ _
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← eq,mul_comm gap,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (lo z.property) (lo w.property) pos.le
      (src.mass_pos _).le) hg
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hg)
    have le := mul_le_mul_of_nonneg_right (mul_le_mul (hi z.property) (hi w.property)
      (src.mass_pos _).le (src.mass_pos high).le) hg
    change dist z.val w.val ^ 2 ≤ src.mass high ^ 2 * gap
    linarith only [eq,le,sq_nonneg (dist z.val w.val)]

theorem control (hd : Distance d) (conv : Convex ℝ (klein '' K)) (onto : f '' K = K)
    (hL : 1 ≤ L) (bounds : LipschitzBounds d K f L) {ext : ideal K ≃ₜ ideal K}
    (he : ExtendsTo K f ext) : Controlled (src.transfer dst ext) := by
  intro factor pos
  obtain ⟨lo,plo,hlo⟩ := src.comparable
  obtain ⟨hi,phi,hhi⟩ := dst.comparable
  obtain ⟨base,inside⟩ := src.walls.inside
  let bound := lo * (factor^2 + (1+factor)^2)
  have pb : 0 < bound := by unfold bound; positivity
  obtain ⟨constant,cp,vc⟩ := visual_control hd conv (interior_subset inside) onto hL bounds he
    (bound*lo + 1) (by positivity)
  let move := src.transfer dst ext
  refine ⟨√(hi * constant * hi),by positivity,?_⟩
  intro x y z hxy
  by_cases zero : dist x.val z.val = 0
  · rw [zero,mul_zero] at hxy
    have eq : x = y := Subtype.ext (dist_eq_zero.mp (le_antisymm hxy dist_nonneg))
    rw [eq,dist_self]; positivity
  have pxz : 0 < dist x.val z.val := lt_of_le_of_ne dist_nonneg (Ne.symm zero)
  have hzy : dist z.val y.val ≤ (1+factor)*dist x.val z.val := by
    linarith [dist_triangle z.val x.val y.val,dist_comm z.val x.val]
  have estimate : chordSq (src.homeo x).val (src.homeo y).val +
      chordSq (src.homeo z).val (src.homeo y).val ≤ bound * dist x.val z.val ^ 2 := by
    refine (add_le_add (hlo x y).1 (hlo z y).1).trans ?_
    calc
      _ ≤ lo * (factor * dist x.val z.val)^2 + lo * ((1+factor) * dist x.val z.val)^2 := by gcongr
      _ = _ := by unfold bound; ring
  have last := (hlo x z).2
  have gap := pos_of_mul_pos_right ((sq_pos_of_pos pxz).trans_le last) plo.le
  have d1 := vc (src.homeo x) (src.homeo y) (src.homeo z)
    (estimate.trans_lt (by linarith only [gap,mul_le_mul_of_nonneg_left last pb.le]))
  rw [← src.conjugate dst ext,← src.conjugate dst ext,← src.conjugate dst ext] at d1
  have d2 := (hhi (move x) (move y)).2.trans (mul_le_mul_of_nonneg_left
    (d1.trans (mul_le_mul_of_nonneg_left (hhi (move x) (move z)).1 cp.le)) phi.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact d2.trans_eq (by simp only [move,mul_assoc])

theorem transport (hd : Distance d) (conv : Convex ℝ (klein '' K)) (null : NullAtInfinity K)
    (onto : f '' K = K) (hL : 1 ≤ L) (bounds : LipschitzBounds d K f L)
    (planes : ∀ i, f '' plane (n (p i)) = plane (m (q i))) :
    ∃ tr : Transport src.height dst.height src.center src.rad dst.center dst.rad,
      ∀ i j, f '' plane (n i.val) = plane (m j.val) → tr.Matches i j := by
  obtain ⟨base,inside⟩ := src.walls.inside
  obtain ⟨ext,he,mark⟩ := boundary_homeo hd conv (interior_subset inside) onto hL bounds
  exact ⟨⟨src.carpet null,dst.carpet null,src.null_residue null,dst.null_residue null,
    src.transfer dst ext,src.ends dst (fun i => mark _ _ (src.walls.unit _) (dst.walls.unit _)
      (src.walls.inc _) (planes i)),src.control dst hd conv onto hL bounds he⟩,
    fun i j eq => src.holes dst (mark _ _ (src.walls.unit _) (dst.walls.unit _) (src.walls.inc _) eq)⟩

end Chart
end CFMP7.Descent.Rigidity.WallStep
