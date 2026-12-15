import Lean_Code.Proofs.Descent.Interpolation
import Lean_Code.Foundations.Descent.Chart
import Mathlib.Topology.Connected.LocPathConnected

/-! R2 §3. Every sufficiently small ball in a half-space chart is
path connected. The inverse chart is continuous by the distance law. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent CFMP7.Descent.Rigidity Filter Topology Set Metric
open CFMPA.Descent.Marking
open scoped unitInterval

private theorem arc_mem {b : Prop} {s : ℝ} (t : I) (x y : H)
    (hx : x.val ∈ modelBall b s) (hy : y.val ∈ modelBall b s) :
    (arc t x y).val ∈ modelBall b s := by
  refine ⟨(arc _ _ _).property.1,(arc _ _ _).property.2,?_,?_⟩
  · have hn : 1 ≤ -lorentz (chord t x y) (chord t x y) := by
      unfold chord
      rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val (_+_),lorentz_swap y.val (_+_),
        lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_scale,lorentz_scale,
        lorentz_swap y.val x.val,x.property.1,y.property.1]
      nlinarith only [mul_le_mul_of_nonneg_left (product_one x y)
        (mul_nonneg (sub_nonneg.mpr t.property.2) t.property.1)]
    have hi := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn)
    refine lt_of_le_of_lt (mul_le_of_le_one_left (chord_time t x y).le hi) ?_
    change (1-t.val) * x.val 0 + t.val * y.val 0 < Real.cosh s
    rcases t.property.1.eq_or_lt with h|h
    · simpa [← h] using hx.2.2.1
    nlinarith only [mul_lt_mul_of_pos_left hy.2.2.1 h,
      mul_le_mul_of_nonneg_left hx.2.2.1.le (sub_nonneg.mpr t.property.2)]
  · intro hb
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hx.2.2.2 hb))
        (mul_nonneg t.property.1 (hy.2.2.2 hb)))

variable {Y : Type} [MetricSpace Y] {bd : Set Y}

theorem small_ball_path (y : Y) (h : LocalChart bd y) :
    ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → s < r → IsPathConnected (ball y s) := by
  obtain ⟨r,φ,hr,h0,hb,_,hd⟩ := h
  let E := hb.equiv φ
  have ci : Continuous (fun z => (E.symm z).val) := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hc : Continuous (fun z : modelBall (y ∈ bd) r => -lorentz z.val x.val) := by
      exact (show Continuous (fun w : V4 => -lorentz w x.val) by unfold lorentz;fun_prop).comp continuous_subtype_val
    have hl : -lorentz x.val x.val < Real.cosh ε := by
      rw [x.property.1,neg_neg,← Real.cosh_zero];exact (cosh_lt le_rfl hε.le).mpr hε
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hl)] with z hz
    apply (cosh_lt dist_nonneg hε.le).mp
    rw [hd _ (E.symm z).property _ (E.symm x).property]
    change -lorentz (E (E.symm z)).val (E (E.symm x)).val < Real.cosh ε
    simpa using hz
  have hy : y ∈ ball y r := mem_ball_self hr
  refine ⟨r,hr,fun s hs hsr => ⟨y,mem_ball_self hs,?_⟩⟩
  intro z hz
  have hz' := ball_subset_ball hsr.le hz
  have ht (w : Y) (hw : w ∈ ball y r) : w ∈ ball y s ↔ φ w 0 < Real.cosh s := by
    rw [mem_ball,← cosh_lt dist_nonneg hs.le,hd _ hw _ hy,h0];simp [lorentz]
  let x : H := ⟨φ y,(hb.mapsTo hy).1,(hb.mapsTo hy).2.1⟩
  let v : H := ⟨φ z,(hb.mapsTo hz').1,(hb.mapsTo hz').2.1⟩
  have hm (t : I) : (arc t x v).val ∈ modelBall (y ∈ bd) s := arc_mem t x v
    ⟨x.property.1,x.property.2,(ht y hy).mp (mem_ball_self hs),(hb.mapsTo hy).2.2.2⟩
    ⟨v.property.1,v.property.2,(ht z hz').mp hz,(hb.mapsTo hz').2.2.2⟩
  let c (t : I) : modelBall (y ∈ bd) r := ⟨(arc t x v).val,(arc t x v).property.1,
    (arc t x v).property.2, (hm t).2.2.1.trans ((cosh_lt hs.le hr.le).mpr hsr),(hm t).2.2.2⟩
  have cc : Continuous c := by
    have hc : Continuous (fun t : I => chord t x v) := by unfold chord;fun_prop
    have hl : Continuous (fun t : I => lorentz (chord t x v) (chord t x v)) := by
      unfold lorentz;fun_prop
    exact ((hl.neg.sqrt.inv₀ (fun t => (Real.sqrt_pos.mpr
      (neg_pos.mpr (chord_norm t x v))).ne')).smul hc).subtype_mk _
  refine ⟨⟨⟨fun t => (E.symm (c t)).val,ci.comp cc⟩,?_,?_⟩,?_⟩
  · change (E.symm (c 0)).val = y
    rw [show c 0 = E ⟨y,hy⟩ from Subtype.ext (congrArg (fun w : H => w.val) (arc_zero x v)),
      E.symm_apply_apply]
  · change (E.symm (c 1)).val = z
    rw [show c 1 = E ⟨z,hz'⟩ from Subtype.ext (congrArg (fun w : H => w.val) (arc_one x v)),
      E.symm_apply_apply]
  · intro t
    apply (ht _ (E.symm (c t)).property).mpr
    change (E (E.symm (c t))).val 0 < Real.cosh s
    rw [E.apply_symm_apply]
    exact (hm t).2.2.1

theorem small_ball (y : Y) (h : LocalChart bd y) :
    ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → s < r → IsPreconnected (ball y s) := by
  obtain ⟨r,hr,hp⟩ := small_ball_path y h
  exact ⟨r,hr,fun s hs ht => (hp s hs ht).isConnected.isPreconnected⟩

theorem chart_loc_path (h : ∀ y, LocalChart bd y) : LocPathConnectedSpace Y := by
  constructor
  intro y
  rw [hasBasis_self]
  intro s hs
  obtain ⟨r,hr,hp⟩ := small_ball_path y (h y)
  obtain ⟨d,hd,hds⟩ := Metric.mem_nhds_iff.mp hs
  have hm := half_pos (lt_min hr hd)
  exact ⟨ball y _,ball_mem_nhds _ hm,hp _ hm ((half_lt_self (lt_min hr hd)).trans_le
    (min_le_left _ _)),(ball_subset_ball (le_trans (half_le_self (lt_min hr hd).le)
    (min_le_right _ _))).trans hds⟩

end CFMPA.Development
