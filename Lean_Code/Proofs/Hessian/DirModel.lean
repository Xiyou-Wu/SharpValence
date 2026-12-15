import Lean_Code.Proofs.Hessian.DirCover
import Lean_Code.Proofs.Local.Lift

/-! Identify the upper half-plane with the totally geodesic plane
bounded by two opposite linear inequalities. This permits reuse of
the radial distance and lifting theorems for convex wall regions. -/
noncomputable section
namespace CFMPA.Dir
open CFMP7.Spec CFMP7.Descent.Rigidity CFMPA.Kojima CFMPA.HalfPlane
open Set Topology Filter

private def walls : Bool → V4 := fun b => ![0,0,0,if b then 1 else -1]

private abbrev Slice := wallRegion walls

private def vec (x : H) (i : Fin 4) : ℝ :=
  ![(x.val.1^2+x.val.2^2+1)/(2*x.val.2),x.val.1/x.val.2,
    (x.val.1^2+x.val.2^2-1)/(2*x.val.2),0] i

private theorem dot (x y : H) : -lorentz (vec x) (vec y) = D x y := by
  have hx := x.property
  have hy := y.property
  simp [lorentz,vec,D]
  field_simp
  ring

private def forward (x : H) : ↥Slice :=
  ⟨⟨vec x,neg_inj.mp ((dot x x).trans (by rw [D_self, neg_neg])),
    by simp [vec];have := x.property;positivity⟩,
    by intro b; simp [walls,vec,lorentz]⟩

private theorem last (x : ↥Slice) : x.val.val 3 = 0 := by
  have h := x.property true
  have k := x.property false
  simp [lorentz,walls] at h k
  linarith

private theorem unit (x : ↥Slice) :
    x.val.val 0 ^ 2 = x.val.val 1 ^ 2 + x.val.val 2 ^ 2 + 1 := by
  have h := x.val.property.1
  rw [lorentz,last] at h
  linarith

private theorem gap (x : ↥Slice) : 0 < x.val.val 0 - x.val.val 2 := by
  nlinarith [x.val.property.2,unit x,sq_nonneg (x.val.val 1)]

private def back (x : ↥Slice) : H :=
  ⟨(x.val.val 1/(x.val.val 0 - x.val.val 2), 1/(x.val.val 0 - x.val.val 2)),one_div_pos.mpr (gap x)⟩

private theorem back_forward (x : H) : back (forward x) = x := by
  have hx := x.property
  have he : vec x 0 - vec x 2 = 1 / x.val.2 := by
    simp [vec]
    field_simp
    ring
  apply Subtype.ext
  apply Prod.ext
  all_goals simp only [back,forward,he]
  · change x.val.1 / x.val.2 / (1 / x.val.2) = _
    field_simp
  field_simp

private theorem forward_back (x : ↥Slice) : forward (back x) = x := by
  have hp := gap x
  have he := unit x
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change vec (back x) i = _
  fin_cases i <;> simp [vec,back]
  · field_simp; linarith
  · field_simp
  · field_simp; linarith
  · exact (last x).symm

private def chart : H ≃ₜ ↥Slice where
  toFun := forward
  invFun := back
  left_inv := back_forward
  right_inv := forward_back
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    change Continuous (fun x : H => vec x i)
    fin_cases i <;> simp [vec] <;> fun_prop (disch := intro x; have := x.property; positivity)
  continuous_invFun := by
    have h (i : Fin 4) : Continuous (fun x : ↥Slice => x.val.val i) :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
    unfold back
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (h 1).div ((h 0).sub (h 2)) (fun x => (gap x).ne')
    exact continuous_const.div ((h 0).sub (h 2)) (fun x => (gap x).ne')

private theorem chord (x y : ↥Slice) :
    -lorentz x.val.val y.val.val = D (chart.symm x) (chart.symm y) := by
  change _ = D (back x) (back y)
  rw [← dot]
  have hx : vec (back x) = x.val.val := congrArg (fun z : ↥Slice => z.val.val) (forward_back x)
  have hy : vec (back y) = y.val.val := congrArg (fun z : ↥Slice => z.val.val) (forward_back y)
  rw [hx,hy]

theorem D_global (g : H ≃ₜ H)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, D (g x) (g y) = D x y) (x y : H) :
    D (g x) (g y) = D x y := by
  let f := chart.symm.trans (g.trans chart)
  have hm (x) : ∀ᶠ y in 𝓝 x, hypDist (f x).val (f y).val = hypDist x.val y.val := by
    filter_upwards [(chart.symm.continuous.tendsto x).eventually (h (chart.symm x))] with y hy
    rw [hypDist,hypDist,chord,chord]
    simpa [f] using congrArg CFMP7.Hyperbolic.invCosh hy
  have hn (x) : ∀ᶠ y in 𝓝 x, hypDist (f.symm x).val (f.symm y).val = hypDist x.val y.val := by
    filter_upwards [(f.symm.continuous.tendsto x).eventually (hm (f.symm x))] with y hy
    simpa using hy.symm
  have hh (u v) : hypDist (f u).val (f v).val = hypDist u.val v.val :=
    le_antisymm (distance_le _ hm _ _) (by simpa using distance_le f.symm hn (f u) (f v))
  have he := (hyp_distance (f (chart x)).val (f (chart y)).val).2
  rw [hh,(hyp_distance _ _).2,chord,chord] at he
  simpa [f] using he.symm

variable {Y : Type} [TopologicalSpace Y]

theorem H_connected : PreconnectedSpace H := by
  letI := connected_wall (chart ⟨(0,1),zero_lt_one⟩)
  refine ⟨?_⟩
  simpa [chart.symm.surjective.range_eq] using isPreconnected_univ.image chart.symm chart.symm.continuous.continuousOn

theorem H_lift {q : H → Y} (hq : IsCoveringMap q)
    (x y : H) (he : q x = q y) : ∃ f : H → H,
      Continuous f ∧ (∀ z, q (f z) = q z) ∧ f x = y := by
  have hp := hq.comp_homeomorph chart.symm
  obtain ⟨f,hf,ha,hb⟩ := lift_map hp hp.continuous (chart x) (chart y) (by simpa using he)
  exact ⟨chart.symm ∘ f ∘ chart, chart.symm.continuous.comp (hf.comp chart.continuous),
    fun z => by simpa using ha (chart z), by simp [hb]⟩

end CFMPA.Dir
