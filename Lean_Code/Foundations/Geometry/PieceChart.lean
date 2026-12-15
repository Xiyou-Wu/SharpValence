import Lean_Code.Foundations.Geometry.Center
import Lean_Code.Foundations.Descent.Chart
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! R1 §6. Exact sectors at every point of a block. This gives ball
    and half-ball charts away from the original hexagonal faces. -/
noncomputable section
namespace CFMP7.Frame
open Realization Hyperbolic Spec Real Filter
open scoped Topology

theorem small_radius {P : V4 → Prop} (hp : ∀ᶠ u in 𝓝 pole, P u) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : V4, lorentz u u = -1 → 0 < u 0 → u 0 < cosh r → P u := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hp
  have hc : Continuous (fun r : ℝ => cosh r ^ 2) := by fun_prop
  have hs : ∀ᶠ r in 𝓝 (0 : ℝ), cosh r ^ 2 < ε^2 + 1 :=
    (hc.tendsto 0).eventually (eventually_lt_nhds (by simp [sq_pos_of_pos hε]))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hs
  have hr := hd (y := δ/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  refine ⟨δ/2, by positivity, ?_⟩
  intro u hu h0 h1
  have he : u 0 ^ 2 < ε^2 + 1 := lt_trans (by nlinarith only [h1,h0]) hr
  unfold lorentz at hu
  have h2 : 1 ≤ u 0 := by
    nlinarith only [hu,h0,sq_nonneg (u 1),sq_nonneg (u 2),sq_nonneg (u 3)]
  apply h
  rw [dist_pi_lt_iff hε]
  intro j
  rw [Real.dist_eq, abs_lt]
  fin_cases j <;> simp [pole] <;> constructor <;>
    nlinarith only [hu,h2,hε,he,sq_nonneg (u 1),sq_nonneg (u 2),sq_nonneg (u 3)]

variable {A : Realization.Gram}

theorem scale_pos {x : Vec} (hx : Block A x) : 0 < (√(-form A x x))⁻¹ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (timelike hx)))

theorem unproject (x : Vec) (hu : form A x x = -1)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, row A x i ≤ 0) :
    ∃ y : Piece A, Realization.normalize A y.val = x := by
  let m := ∑ i, x i
  have hn : x ≠ 0 := by intro hh; simp [hh,form] at hu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hm : 0 < m := Finset.sum_pos' (fun i _ => hx i)
    ⟨i,Finset.mem_univ _,(hx i).lt_of_ne (Ne.symm hi)⟩
  have hb : Block A (scale m⁻¹ x) := by
    refine ⟨fun i => mul_nonneg (inv_pos.mpr hm).le (hx i), ?_, ?_⟩
    · simp [scale,← Finset.mul_sum,m,hm.ne']
    · intro i
      rw [row_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hm).le (hr i)
  refine ⟨⟨_,hb⟩, ?_⟩
  change Realization.normalize A (scale m⁻¹ x) = _
  rw [normalize_scale _ (inv_pos.mpr hm),Realization.normalize,hu]
  funext i
  simp [scale]

variable {h : Ordinary A}

/-- A point belongs to the truncation boundary precisely when its
    normalized coefficient vector has a vanishing polar row. -/
def trunc (A : Realization.Gram) (h : Ordinary A) : Set (Body A h) :=
  {y | ∃ i, row A y.pt.val i = 0}

def sector (x : Body A h) (F : Vec ≃ₗ[ℝ] V4) (r : ℝ) : Set V4 :=
  modelBall (x ∈ trunc A h) r ∩ {u | ∀ i, x.pt.val i = 0 → 0 ≤ F.symm u i}

/-- The radius may depend on the block and the center. Only the original
    faces which contain the center impose extra homogeneous half-spaces. -/
theorem sector_chart (x : Body A h) (F : Vec ≃ₗ[ℝ] V4)
    (hF : ∀ u v, lorentz (F u) (F v) = form A u v)
    (hc : F (Realization.normalize A x.pt.val) = pole)
    (hcut : ∀ i, row A x.pt.val i = 0 → ∀ u, F u 3 = -row A u i) :
    let φ := fun y : Body A h => F (Realization.normalize A y.pt.val)
    ∃ r : ℝ, 0 < r ∧ Set.BijOn φ (Metric.ball x r) (sector x F r) ∧
      (∀ y ∈ Metric.ball x r, y ∈ trunc A h ↔ x ∈ trunc A h ∧ φ y 3 = 0) ∧
      ∀ y z, cosh (dist y z) = -lorentz (φ y) (φ z) := by
  intro φ
  have hc' : φ x = pole := hc
  have hd (y z : Body A h) : cosh (dist y z) = -lorentz (φ y) (φ z) := by
    simp only [φ,hF,cosh_dist]
  have h0 (y : Body A h) : cosh (dist y x) = φ y 0 := by
    rw [hd,hc']
    simp [lorentz,pole]
  have he (y : Body A h) : lorentz (φ y) (φ y) = -1 := by
    rw [show φ y = F _ from rfl, hF]
    exact normalized_unit y.pt.property
  have hi (y : Body A h) : F.symm (φ y) = Realization.normalize A y.pt.val :=
    F.symm_apply_apply _
  have hn : F.symm pole = Realization.normalize A x.pt.val := by rw [← hc']; exact hi _
  have hpos : ∀ᶠ u in 𝓝 pole, ∀ i, x.pt.val i ≠ 0 → 0 < F.symm u i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hz : x.pt.val i = 0
    · exact Eventually.of_forall (fun _ n => (n hz).elim)
    have H := (continuous_apply i).comp F.symm.toLinearMap.continuous_of_finiteDimensional
    have hx : 0 < F.symm pole i := by
      rw [hn]
      exact mul_pos (scale_pos x.pt.property) ((x.pt.property.nonneg i).lt_of_ne (Ne.symm hz))
    exact ((H.tendsto pole).eventually (eventually_gt_nhds hx)).mono fun _ hu _ => hu
  have hrow : ∀ᶠ u in 𝓝 pole, ∀ i, row A x.pt.val i ≠ 0 → row A (F.symm u) i < 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hz : row A x.pt.val i = 0
    · exact Eventually.of_forall (fun _ n => (n hz).elim)
    have H : Continuous (fun u => row A (F.symm u) i) := by
      have hh : Continuous F.symm := F.symm.toLinearMap.continuous_of_finiteDimensional
      unfold row
      fun_prop
    have hp : row A (F.symm pole) i < 0 := by
      rw [hn,Realization.normalize,row_scale]
      exact mul_neg_of_pos_of_neg (scale_pos x.pt.property) ((x.pt.property.cut i).lt_of_ne hz)
    exact ((H.tendsto pole).eventually (eventually_lt_nhds hp)).mono fun _ hu _ => hu
  obtain ⟨r,hr,hs⟩ := small_radius (hpos.and hrow)
  have small (y : Body A h) : y ∈ Metric.ball x r ↔ φ y 0 < cosh r := by
    rw [Metric.mem_ball,← Descent.cosh_lt dist_nonneg hr.le,h0]
  have hp (y : Body A h) : 0 < φ y 0 := (h0 y) ▸ Real.cosh_pos _
  have cut (i : Idx) (hxi : row A x.pt.val i = 0) (y : Body A h) :
      φ y 3 = -((√(-form A y.pt.val y.pt.val))⁻¹ * row A y.pt.val i) := by
    unfold φ
    rw [hcut i hxi, Realization.normalize, row_scale]
  refine ⟨r,hr,⟨?_,?_,?_⟩,?_,hd⟩
  · intro y hy
    refine ⟨⟨he y,hp y,(small y).mp hy,?_⟩,?_⟩
    rotate_left
    ·
      intro i _
      rw [hi]
      exact mul_nonneg (scale_pos y.pt.property).le (y.pt.property.nonneg i)
    rintro ⟨i,hxi⟩
    rw [cut i hxi]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (scale_pos y.pt.property).le
      (y.pt.property.cut i))
  · intro y _ z _ hyz
    apply eq_of_dist_eq_zero
    by_contra hn
    have HH := Gram.cosh_gt_one (lt_of_le_of_ne dist_nonneg (Ne.symm hn))
    rw [hd,hyz,he,neg_neg] at HH
    exact HH.false
  · intro u hu
    obtain ⟨⟨hunit,hu0,hu1,hub⟩,hsec⟩ := hu
    obtain ⟨hu',hr'⟩ := hs u hunit hu0 hu1
    have heq : form A (F.symm u) (F.symm u) = -1 := by
      rw [← hF, F.apply_symm_apply, hunit]
    have hrows (i : Idx) : row A (F.symm u) i ≤ 0 := by
      by_cases hz : row A x.pt.val i = 0
      · have hk := hcut i hz (F.symm u)
        rw [F.apply_symm_apply] at hk
        linarith only [hk,hub ⟨i,hz⟩]
      exact (hr' i hz).le
    have hnonneg (i : Idx) : 0 ≤ F.symm u i := by
      by_cases hz : x.pt.val i = 0
      · exact hsec i hz
      exact (hu' i hz).le
    obtain ⟨y,hy⟩ := unproject (F.symm u) heq hnonneg hrows
    have eq : φ ⟨y⟩ = u := by
      change F (Realization.normalize A y.val) = u
      rw [hy, F.apply_symm_apply]
    exact ⟨⟨y⟩,(small _).mpr (by rw [eq]; exact hu1),eq⟩
  · intro y hy
    constructor
    · rintro ⟨i,hyi⟩
      have hx' : row A x.pt.val i = 0 := by
        by_contra hn'
        have H := (hs _ (he y) (hp y) ((small y).mp hy)).2 i hn'
        rw [hi,Realization.normalize,row_scale,hyi,mul_zero] at H
        exact H.false
      exact ⟨⟨i,hx'⟩, by rw [cut i hx',hyi,mul_zero,neg_zero]⟩
    · rintro ⟨⟨i,hxi⟩,h3⟩
      rw [cut i hxi,neg_eq_zero] at h3
      exact ⟨i,(mul_eq_zero.mp h3).resolve_left (scale_pos y.pt.property).ne'⟩

theorem local_chart (x : Body A h) (hx : ∀ i, 0 < x.pt.val i) :
    LocalChart (trunc A h) x := by
  obtain ⟨F,hF,hc,hcut⟩ := centered h x.pt
  obtain ⟨r,hr,hbij,hbd,hd⟩ := sector_chart x F hF hc hcut
  have he : sector x F r = modelBall (x ∈ trunc A h) r := by
    ext u
    exact ⟨fun h => h.1, fun h => ⟨h,fun i hi => ((hx i).ne' hi).elim⟩⟩
  rw [he] at hbij
  exact ⟨r,_,hr,hc,hbij,hbd,fun y _ z _ => hd y z⟩

end CFMP7.Frame
