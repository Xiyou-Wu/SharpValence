import Lean_Code.Proofs.Local.RadialMetric

/-! A point is interior exactly when small segments terminating there
can be continued to the opposite side. Express this intrinsically so
the test works in any local isometry. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open Real

def Opposes {X : Type} [TopologicalSpace X] (g : X → X → ℝ) (x : X) :=
  ∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, ∃ z ∈ U, g z x = g y x ∧ g z y = 1 - 2*g y x ^ 2

def reflectAt (x y : H) := (-2*lorentz y.val x.val) • x.val + (-1:ℝ) • y.val

theorem reflect_facts (x y : H) :
    lorentz (reflectAt x y) x.val = lorentz y.val x.val ∧
    lorentz (reflectAt x y) y.val = 1-2*lorentz y.val x.val ^ 2 ∧
    lorentz (reflectAt x y) (reflectAt x y) = -1 := by
  have ha : lorentz (reflectAt x y) x.val = lorentz y.val x.val := by
    rw [reflectAt,lorentz_add,lorentz_scale,lorentz_scale,x.property.1]
    ring
  have hb : lorentz (reflectAt x y) y.val = 1-2*lorentz y.val x.val ^ 2 := by
    rw [reflectAt,lorentz_add,lorentz_scale,lorentz_scale,y.property.1,lorentz_swap x.val]
    ring
  refine ⟨ha,hb,?_⟩
  conv_lhs => arg 1;unfold reflectAt
  rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val,lorentz_swap y.val (reflectAt x y),ha,hb]
  ring

theorem reflect_unique (x y z : H) (h : lorentz z.val x.val = lorentz y.val x.val)
    (e : lorentz z.val y.val = 1-2*lorentz y.val x.val ^ 2) : z.val = reflectAt x y := by
  obtain ⟨hr,_,he⟩ := reflect_facts x y
  have hz : lorentz (reflectAt x y) z.val = -1 := by
    rw [reflectAt,lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val z.val,
      lorentz_swap y.val z.val,h,e]
    ring
  let v := z.val + (-1:ℝ) • reflectAt x y
  have hv : lorentz v x.val = 0 := by
    rw [show v = _ from rfl,lorentz_add,lorentz_scale,h,hr];ring
  have h₁ : lorentz v z.val = 0 := by
    unfold v;rw [lorentz_add,lorentz_scale,z.property.1,hz];ring
  have h₂ : lorentz v (reflectAt x y) = 0 := by
    unfold v;rw [lorentz_add,lorentz_scale,lorentz_swap z.val _,hz,he];ring
  have h₃ : lorentz v v = 0 := by
    conv_lhs => arg 1;unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap z.val _,lorentz_swap (reflectAt x y) v,h₁,h₂];ring
  have eq := (tangent_positive x v hv).2 h₃
  simpa [v,← sub_eq_add_neg,sub_eq_zero] using eq

theorem wall_opposes {W : Type} {n : W → V4} (hn : WallNormals n) (x : wallRegion n) :
    Opposes (fun a b : wallRegion n => lorentz (vec a) (vec b)) x ↔
      x.val ∈ interior (wallRegion n) := by
  constructor
  · intro h
    apply wall_interior hn.1 (fun i j he => (hn.2 _ _ he).1)
    intro i
    refine (x.property i).lt_of_ne (fun hi => ?_)
    obtain ⟨u,hu⟩ := Review.Walls.point_off hn i
    have hc : Continuous (fun t => CFMPA.Descent.Marking.wallArc t x u) :=
      CFMPA.Descent.Marking.continuous_wallArc continuous_id continuous_const continuous_const
    have he : CFMPA.Descent.Marking.wallArc 0 x u = x :=
      Subtype.ext (CFMPA.Descent.Marking.arc_zero _ _)
    have H := (hc.tendsto 0).eventually (he.symm ▸ h univ univ_mem)
    haveI : (𝓝[>] (0:unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
    obtain ⟨t,ht,z,_,hz,ez⟩ := ((show ∀ᶠ t in 𝓝[>] (0:unitInterval), 0 < t from
      self_mem_nhdsWithin).and (H.filter_mono nhdsWithin_le_nhds)).exists
    let y := CFMPA.Descent.Marking.wallArc t x u
    have hy : lorentz (vec y) (n i) < 0 := by
      change lorentz (CFMP7.Descent.Rigidity.normalize
        (CFMPA.Descent.Marking.chord t x.val u.val)) _ < 0
      rw [CFMP7.Descent.Rigidity.normalize,lorentz_scale]
      apply mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr
        (CFMPA.Descent.Marking.chord_norm _ _ _))))
      rw [CFMPA.Descent.Marking.chord,lorentz_add,lorentz_scale,lorentz_scale,hi,mul_zero,zero_add]
      exact mul_neg_of_pos_of_neg ht hu
    have H' := z.property i
    rw [he] at hz ez
    rw [reflect_unique x.val y.val z.val hz ez,reflectAt,lorentz_add,lorentz_scale,lorentz_scale,
      hi,mul_zero] at H'
    exact (not_le_of_gt (show 0 < 0 + -1*lorentz (vec y) (n i) by linarith)) H'
  intro hx U hu
  obtain ⟨V,hv,hvu⟩ := (mem_nhds_subtype _ _ _).mp hu
  have hv' := inter_mem hv (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨R,hr,hrv⟩ := (mem_nhds_subtype _ _ _).mp hv'
  have hc : Continuous (fun y : wallRegion n => reflectAt x.val y.val) := by
    exact (continuous_const.mul ((continuous_wall x.val.val).comp continuous_subtype_val)).smul continuous_const |>.add (continuous_const.smul (continuous_subtype_val.comp continuous_subtype_val))
  have he : reflectAt x.val x.val = x.val.val := by
    rw [reflectAt,x.val.property.1];module
  have HH := (hc.tendsto x).eventually (he.symm ▸ hr)
  have ht := ((continuous_apply 0).comp hc).tendsto x
  have HP := ht.eventually (eventually_gt_nhds (show 0 < reflectAt x.val x.val 0 by
    rw [he];exact x.val.property.2))
  filter_upwards [HH,HP] with y hy hp
  obtain ⟨ha,hb,hc⟩ := reflect_facts x.val y.val
  let z : H := ⟨_,hc,hp⟩
  obtain ⟨hz,hz'⟩ := hrv (show z.val ∈ R from hy)
  exact ⟨⟨z,hz'⟩,hvu hz,ha,hb⟩

end CFMPA.Kojima
