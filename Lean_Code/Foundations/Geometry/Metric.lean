import Lean_Code.Foundations.Geometry.Realization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Isometry

/-! Adapted from CFMP8.Metric. Hyperbolic metric on an individual normalized piece. The metric on a
    glued quotient needs a separate local development argument. -/
noncomputable section
namespace CFMP7.Hyperbolic
open Realization

variable {A : Gram} {x y z : Vec}

theorem fsub (A : Gram) (x y z : Vec) :
    form A (x-y) z = form A x z - form A y z := by
  simp [form, sub_mul, Finset.sum_sub_distrib]

theorem fscale (A : Gram) (t : ℝ) (x y : Vec) :
    form A (scale t x) y = t * form A x y := by
  simp [form, scale, Finset.mul_sum, mul_assoc]

theorem ortho_nonneg (h : Ordinary A) (hy : Block A y) (hu : form A x y = 0) :
    0 ≤ form A x x := by
  let t := time A x / time A y
  have zero : time A (x - scale t y) = 0 := by
    unfold t
    rw [time_sub_scale, div_mul_cancel₀ _ (time_pos h hy).ne', sub_self]
  have hn : 0 ≤ form A (x - scale t y) (x - scale t y) := by
    by_cases hn : x - scale t y = 0
    · rw [hn]
      simp [form]
    exact ((signature_witness h).1 _ zero hn).le
  rw [form_difference, form_scale, form_symm A x (scale t y), fscale,
    form_symm A y x, hu] at hn
  linarith only [hn, mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg t)
    (timelike hy).le]

theorem cauchy_lower (h : Ordinary A) (hy : Block A y)
    (hx : form A x y = 0) (hz : form A z y = 0)
    (px : 0 < form A x x) (pz : 0 < form A z z) :
    -(Real.sqrt (form A x x) * Real.sqrt (form A z z)) ≤ form A x z := by
  let s := Real.sqrt (form A x x)
  let t := Real.sqrt (form A z z)
  have hs : s^2 = form A x x := Real.sq_sqrt px.le
  have ht : t^2 = form A z z := Real.sq_sqrt pz.le
  have hp : 0 < 2*(s*t) := by unfold s t; positivity
  have hw : form A (scale t x - scale (-s) z) y = 0 := by
    rw [fsub, fscale, fscale, hx, hz]; ring
  have hh := ortho_nonneg h hy hw
  rw [form_difference, form_scale, form_scale, form_scale, ← hs, ← ht] at hh
  change -(s*t) ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

def tangent (A : Gram) (x y : Vec) : Vec :=
  normalize A x - scale (distCosh A x y) (normalize A y)

theorem tangent_ortho (hy : Block A y) : form A (tangent A x y) y = 0 := by
  have hn : form A (tangent A x y) (normalize A y) = 0 := by
    rw [tangent, fsub, fscale, normalized_unit hy, distCosh]
    ring
  have hs := (Real.sqrt_pos.mpr (neg_pos.mpr (timelike hy))).ne'
  rw [form_symm, Realization.normalize, fscale, form_symm A y (tangent A x y)] at hn
  exact (mul_eq_zero.mp hn).resolve_left (inv_ne_zero hs)

theorem tangent_form (hy : Block A y) :
    form A (tangent A x y) (tangent A z y) =
      distCosh A x y * distCosh A z y - distCosh A x z := by
  rw [tangent, tangent, fsub, fscale, form_symm, fsub, fscale,
    form_symm A (normalize A y) (_ - _), fsub, fscale, normalized_unit hy,
    form_symm A (normalize A z) (normalize A x), form_symm A (normalize A y) (normalize A x)]
  unfold distCosh
  ring

theorem one_le_distCosh (h : Ordinary A) (hx : Block A x) (hy : Block A y) :
    1 ≤ distCosh A x y := by
  by_cases ne : x = y
  · subst y; rw [distCosh_self hx]
  exact (distCosh_gt_one h hx hy ne).le

theorem cosh_triangle (h : Ordinary A) (hx : Block A x) (hy : Block A y) (hz : Block A z) :
    distCosh A x z ≤ distCosh A x y * distCosh A z y +
      Real.sqrt (distCosh A x y ^ 2 - 1) * Real.sqrt (distCosh A z y ^ 2 - 1) := by
  have sym : distCosh A z y = distCosh A y z := by
    unfold distCosh; rw [form_symm]
  by_cases eq : x = y
  · subst x; simp [distCosh_self hy, sym]
  by_cases eq' : z = y
  · subst z; simp [distCosh_self hy]
  have px : 0 < form A (tangent A x y) (tangent A x y) := by
    rw [tangent_form hy, distCosh_self hx]; nlinarith [distCosh_gt_one h hx hy eq]
  have pz : 0 < form A (tangent A z y) (tangent A z y) := by
    rw [tangent_form hy, distCosh_self hz]; nlinarith [distCosh_gt_one h hz hy eq']
  have hc := cauchy_lower h hy (tangent_ortho hy) (tangent_ortho hy) px pz
  rw [tangent_form hy, tangent_form hy, tangent_form hy, distCosh_self hx,
      distCosh_self hz, ← pow_two, ← pow_two] at hc
  linarith only [hc]


/- The logarithmic inverse of cosh on [1,∞). This explicit definition
   uses only the elementary real functions present in the pinned cache. -/
def invCosh (t : ℝ) : ℝ := Real.log (t + Real.sqrt (t^2 - 1))

theorem invCosh_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ invCosh t :=
  Real.log_nonneg (le_add_of_le_of_nonneg ht (Real.sqrt_nonneg _))

theorem invCosh_mono {t u : ℝ} (ht : 1 ≤ t) (h : t ≤ u) :
    invCosh t ≤ invCosh u := by
  have tp : 0 < t := by linarith
  apply Real.log_le_log (by positivity)
  gcongr

theorem invCosh_hyp {t : ℝ} (ht : 1 ≤ t) :
    Real.cosh (invCosh t) = t ∧ Real.sinh (invCosh t) = Real.sqrt (t^2-1) := by
  have hp : 0 < t := by linarith
  have inv : (t + Real.sqrt (t^2-1))⁻¹ = t - Real.sqrt (t^2-1) := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [Real.sq_sqrt (show 0 ≤ t^2-1 by nlinarith)]
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, invCosh, Real.exp_log (by positivity), inv]
  constructor <;> ring

theorem invCosh_cosh {t : ℝ} (ht : 0 ≤ t) : invCosh (Real.cosh t) = t := by
  have hs : 0 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  rw [invCosh, ← Real.sinh_sq, Real.sqrt_sq hs, Real.cosh_add_sinh, Real.log_exp]

def distance (A : Gram) (x y : Vec) : ℝ := invCosh (distCosh A x y)

theorem distance_self (hx : Block A x) : distance A x x = 0 := by
  simp [distance, distCosh_self hx, invCosh]

theorem distance_symm (A : Gram) (x y : Vec) : distance A x y = distance A y x := by
  unfold distance distCosh
  rw [form_symm]

theorem distance_pos (h : Ordinary A) (hx : Block A x) (hy : Block A y) (ne : x ≠ y) :
    0 < distance A x y := by
  apply Real.log_pos
  exact lt_add_of_lt_of_nonneg (distCosh_gt_one h hx hy ne) (Real.sqrt_nonneg _)

theorem distance_triangle (h : Ordinary A) (hx : Block A x) (hy : Block A y) (hz : Block A z) :
    distance A x z ≤ distance A x y + distance A y z := by
  rw [distance_symm A y z]
  unfold distance
  have hu := one_le_distCosh h hx hy
  have hv := one_le_distCosh h hz hy
  have hh := add_nonneg (invCosh_nonneg hu) (invCosh_nonneg hv)
  have estimate := invCosh_mono (one_le_distCosh h hx hz) (cosh_triangle h hx hy hz)
  have eq := invCosh_cosh hh
  rw [Real.cosh_add, (invCosh_hyp hu).1, (invCosh_hyp hv).1,
      (invCosh_hyp hu).2, (invCosh_hyp hv).2] at eq
  rw [eq] at estimate
  exact estimate


/- The separate wrapper avoids the ambient product metric on Piece A. -/
structure Body (A : Gram) (h : Ordinary A) where
  pt : Piece A

variable {h : Ordinary A}

instance bodyMetric (A : Gram) (h : Ordinary A) : MetricSpace (Body A h) where
  dist p q := distance A p.pt.val q.pt.val
  dist_self p := distance_self p.pt.property
  dist_comm p q := distance_symm _ _ _
  dist_triangle p q r := distance_triangle h p.pt.property q.pt.property r.pt.property
  eq_of_dist_eq_zero := by
    rintro ⟨p⟩ ⟨q⟩ he
    have eq : p.val = q.val := by
      by_contra ne
      exact (distance_pos h p.property q.property ne).ne' he
    rw [Subtype.ext eq]

def identify (A : Gram) (h : Ordinary A) : Piece A ≃ Body A h where
  toFun := Body.mk
  invFun := Body.pt
  left_inv _ := rfl
  right_inv _ := rfl

theorem continuous_normalize (A : Gram) :
    Continuous (fun p : Piece A => normalize A p.val) := by
  have hf : Continuous (fun p : Piece A => form A p.val p.val) := by
    have hf' : Continuous (fun p : Vec => form A p p) := by
      unfold form row
      fun_prop
    exact hf'.comp continuous_subtype_val
  apply continuous_pi
  intro k
  exact (hf.neg.sqrt.inv₀ (fun p => (Real.sqrt_pos.mpr
    (neg_pos.mpr (timelike p.property))).ne')).mul
      ((continuous_apply k).comp continuous_subtype_val)

theorem distance_continuous (h : Ordinary A) (q : Piece A) :
    Continuous (fun p : Piece A => distance A p.val q.val) := by
  have hc : Continuous (fun p : Piece A => distCosh A p.val q.val) := by
    have hn := continuous_normalize A
    unfold distCosh form
    exact Continuous.neg (continuous_finset_sum _ (fun i _ =>
      ((continuous_apply i).comp hn).mul continuous_const))
  exact (hc.add (((hc.pow 2).sub continuous_const).sqrt)).log fun p =>
    (add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one
      (one_le_distCosh h p.property q.property)) (Real.sqrt_nonneg _)).ne'

theorem identify_continuous (A : Gram) (h : Ordinary A) : Continuous (identify A h) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_dist_tendsto_zero.mpr ?_
  change Filter.Tendsto (fun q : Piece A => distance A q.val p.val) _ _
  have hh := (distance_continuous h p).continuousAt (x := p)
  simpa only [distance_self p.property] using hh.tendsto

instance bodyCompact (A : Gram) (h : Ordinary A) : CompactSpace (Body A h) := by
  constructor
  rw [← (identify A h).surjective.range_eq]
  exact isCompact_range (identify_continuous A h)

theorem bodyComplete (A : Gram) (h : Ordinary A) : CompleteSpace (Body A h) :=
  inferInstance


def chartHomeomorph (A : Gram) (h : Ordinary A) : Piece A ≃ₜ Body A h :=
  (identify_continuous A h).homeoOfEquivCompactToT2

abbrev Side (A : Gram) (h : Ordinary A) (i : Idx) :=
  {p : Body A h // p.pt.val i = 0}

def sideEquiv (A : Gram) (h : Ordinary A) (i : Idx) : Side A h i ≃ Face A i where
  toFun p := ⟨p.val.pt.val, p.val.pt.property, p.property⟩
  invFun x := ⟨⟨⟨x.val,x.property.1⟩⟩, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {B : Gram} {i j : Idx} {σ : Equiv.Perm Idx}

def sideIsometry (ha : Ordinary A) (hb : Ordinary B) (m : Matches A B i σ) :
    IsometryEquiv (Side A ha i) (Side B hb (σ i)) where
  toEquiv := ((sideEquiv A ha i).trans m.faceEquiv).trans (sideEquiv B hb (σ i)).symm
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro p q
    exact congrArg invCosh (face_distCosh m (sideEquiv A ha i p) (sideEquiv A ha i q))

theorem side_map (ha : Ordinary A) (hb : Ordinary B) (m : Matches A B i σ)
    (p : Side A ha i) :
    (sideIsometry ha hb m p).val.pt.val = move σ p.val.pt.val := rfl

def vertexPoint (A : Gram) (h : Ordinary A) (ne : i ≠ j) : Body A h :=
  ⟨⟨corner A i j, (corner_mem A ne).1⟩⟩

theorem length_edge (A : Gram) (h : Ordinary A) (ne : i ≠ j) :
    dist (vertexPoint A h ne) (vertexPoint A h (Ne.symm ne)) = invCosh (edge A i j) :=
  congrArg invCosh (edge_length A ne)

theorem cosh_dist (p q : Body A h) :
    Real.cosh (dist p q) = -form A (normalize A p.pt.val) (normalize A q.pt.val) :=
  (invCosh_hyp (one_le_distCosh h p.pt.property q.pt.property)).1


/- Specialization to the common length assignment used by Glue. -/
variable {T E : Type} {P : Pairing T} (r : EdgeMap P E)
    (X : E → ℝ) (hp : ∀ i, 1 < X i) (hu : ∀ t, Ordinary (gramOf r X hp t))

def paired_isometry (t : T) (i : Idx) :
    IsometryEquiv (Side (gramOf r X hp t) (hu t) i)
      (Side (gramOf r X hp (P.mate t i)) (hu (P.mate t i))
        (P.label t i i)) :=
  sideIsometry _ _ (gramOf_compatible r X hp t i)

theorem paired_move (t : T) (i : Idx)
    (p : Side (gramOf r X hp t) (hu t) i) :
    (paired_isometry r X hp hu t i p).val.pt.val = move (P.label t i) p.val.pt.val := rfl

theorem common_distance (L : E → ℝ) (hl : ∀ i, 0 ≤ L i)
    (hc : ∀ i, X i = Real.cosh (L i)) (t : T) (ne : i ≠ j) :
    let b := hu t
    dist (vertexPoint _ b ne) (vertexPoint _ b (Ne.symm ne)) = L (r.read t i j) := by
  dsimp only
  rw [length_edge, edge_gramOf _ _ _ _ ne, hc]
  exact invCosh_cosh (hl _)

end CFMP7.Hyperbolic


