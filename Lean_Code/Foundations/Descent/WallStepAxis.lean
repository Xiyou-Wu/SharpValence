import Lean_Code.Foundations.Descent.PairDescent
import Lean_Code.Foundations.Descent.VisualMiddle
import Lean_Code.Foundations.Descent.LogCarpet

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Spec Real Set Metric Hyperbolic Topology Filter

structure Walls {I : Type} (K : Set H) (n : I → V4) : Prop where
  closed : IsClosed K
  inside : (interior K).Nonempty
  unit : ∀ i, lorentz (n i) (n i) = 1
  boundary : frontier K = ⋃ i, plane (n i)
  disjoint : Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j)))
  out : ∀ i, ∀ x ∈ K, lorentz x.val (n i) ≤ 0

structure Axis (u v : V4) where
  move : V4 ≃ₗ[ℝ] V4
  iso : ∀ x y, lorentz (move x) (move y) = lorentz x y
  foot : H
  origin : move foot.val = Frame.pole
  height : ℝ
  pos : 0 < height
  first : move u = ![0,0,0,1]
  second : move v = ![sinh height,0,0,-cosh height]

variable {I : Type} {K : Set H} {n : I → V4} {p : Fin 2 → I} {u v : V4}

theorem Walls.inc (walls : Walls K n) (i : I) : plane (n i) ⊆ K := by
  apply Set.Subset.trans _ walls.closed.frontier_subset
  rw [walls.boundary]
  exact subset_iUnion (fun j => plane (n j)) i

theorem Walls.sep (walls : Walls K n) {i j : I} (hne : i ≠ j) : lorentz (n i) (n j) ≤ -1 :=
  separated_normals (walls.unit i) (walls.unit j) (walls.disjoint hne)
    (fun x hx => walls.out j x (walls.inc i hx)) (fun x hx => walls.out i x (walls.inc j hx))

theorem Axis.product (axis : Axis u v) : cosh axis.height = -lorentz v u := by
  rw [← axis.iso,axis.first,axis.second]
  simp [lorentz]

theorem Axis.distance (axis : Axis u v) {d : H → H → ℝ} (hd : Distance d)
    {x y : H} (ends : Ends u v x y) : axis.height = d x y := by
  have eq := (hd x y).2
  rw [ends.formula,← axis.product] at eq
  rw [← invCosh_cosh axis.pos.le,← invCosh_cosh (hd x y).1,eq]

private theorem align (x : H) (hu : lorentz u u = 1) (hx : lorentz x.val u = 0) :
    ∃ move : V4 ≃ₗ[ℝ] V4, (∀ a b, lorentz (move a) (move b) = lorentz a b) ∧
      move x.val = Frame.pole ∧ move u = ![0,0,0,1] := by
  let turn := Frame.boost x.val
  have center : turn x.val = Frame.pole := Frame.boost_center x.property.1 x.property.2
  have zero : turn (-u) 0 = 0 := by
    have eq : lorentz (turn x.val) (turn u) = lorentz x.val u := Frame.boost_inner _ _ _
    rw [center,hx] at eq
    simpa [lorentz,Frame.pole] using eq
  have unit : lorentz (turn (-u)) (turn (-u)) = 1 := by
    unfold turn
    rw [Frame.boost_inner]
    simpa [lorentz] using hu
  obtain ⟨fix,send⟩ := Frame.align_south unit zero
  let flip := Frame.mirror (turn (-u) - Frame.south)
  let move := LinearEquiv.ofBijective (flip.comp turn)
    ((Frame.mirror_equiv _).comp (Frame.boost_bijective _))
  refine ⟨move,fun a b => (Frame.mirror_inner _ _ _).trans (Frame.boost_inner _ _ _),?_,?_⟩
  · change flip (turn x.val) = _
    rw [center]; exact fix
  · have eq : move (-u) = Frame.south := send
    rw [map_neg,neg_eq_iff_eq_neg] at eq
    rw [eq]
    funext j
    fin_cases j <;> simp [Frame.south]

theorem axis_exists (hu : lorentz u u = 1) (hv : lorentz v v = 1)
    (sep : lorentz v u < -1) (out : ∀ x ∈ plane u, lorentz x.val v ≤ 0) :
    Nonempty (Axis u v) := by
  let coeff := -lorentz v u
  have large : 1 < coeff := by unfold coeff; linarith
  let vec := v + coeff • u
  have perp : lorentz vec u = 0 := by unfold vec coeff; rw [lorentz_add,lorentz_scale,hu]; ring
  have dot : lorentz vec v = 1 - coeff^2 := by
    unfold vec coeff; rw [lorentz_add,lorentz_scale,hv,lorentz_swap u v]; ring
  have sq : lorentz vec vec = 1 - coeff^2 := by
    conv_lhs => arg 1; unfold vec
    rw [lorentz_add,lorentz_scale,lorentz_swap u vec,lorentz_swap v vec,perp,dot]; ring
  obtain ⟨foot,scale,ne,hfoot,_⟩ := timelike_lift (show lorentz vec vec < 0 by nlinarith)
  have onWall : lorentz foot.val u = 0 := by rw [hfoot,lorentz_scale,perp,mul_zero]
  have side := out foot onWall
  rw [hfoot,lorentz_scale,dot] at side
  have pos : 0 < scale := lt_of_le_of_ne (by nlinarith [show 1-coeff^2 < 0 by nlinarith]) ne.symm
  have norm := foot.property.1
  rw [hfoot,lorentz_scale,lorentz_swap vec _,lorentz_scale,sq] at norm
  let len := log (coeff + scale⁻¹)
  have big : 1 < coeff + scale⁻¹ := lt_add_of_lt_of_nonneg large (by positivity)
  have ep : exp len = coeff + scale⁻¹ := exp_log (by linarith)
  have em : exp (-len) = coeff - scale⁻¹ := by
    rw [exp_neg,ep]
    apply inv_eq_of_mul_eq_one_right
    field_simp
    linarith only [norm]
  have hc : cosh len = coeff := by rw [cosh_eq,ep,em]; ring
  have hs : sinh len = scale⁻¹ := by rw [sinh_eq,ep,em]; ring
  obtain ⟨move,iso,orig,left⟩ := align foot hu onWall
  refine ⟨⟨move,iso,foot,orig,len,log_pos big,left,?_⟩⟩
  have ev : move vec = scale⁻¹ • Frame.pole := by
    rw [← orig,hfoot,map_smul,inv_smul_smul₀ ne]
  unfold vec at ev
  rw [map_add,map_smul,left] at ev
  rw [eq_sub_of_add_eq ev,hc,hs]
  funext j
  fin_cases j <;> simp [Frame.pole]

theorem Walls.axis (walls : Walls K n) (sep : lorentz (n (p 1)) (n (p 0)) < -1) :
    Nonempty (Axis (n (p 0)) (n (p 1))) :=
  axis_exists (walls.unit _) (walls.unit _) sep (fun x hx => walls.out _ x (walls.inc _ hx))

theorem Walls.test (walls : Walls K n) {w : Space} (hw : ∑ i, w i ^ 2 = 1) :
    w ∈ ideal K ↔ ∀ i, lorentz (light w) (n i) ≤ 0 := by
  constructor
  · intro h i
    have cont : Continuous (fun z : Space => lorentz (light z) (n i)) := by
      change Continuous (fun z : Space => -(1*n i 0)+z 0*n i 1+z 1*n i 2+z 2*n i 3)
      fun_prop
    apply closure_minimal _ (isClosed_le cont continuous_const) h.1
    rintro _ ⟨x,hx,rfl⟩
    have repr : light (klein x) = (x.val 0)⁻¹ • x.val := by
      funext j
      fin_cases j
      · exact (inv_mul_cancel₀ x.property.2.ne').symm
      · exact div_eq_inv_mul _ _
      · exact div_eq_inv_mul _ _
      · exact div_eq_inv_mul _ _
    change lorentz (light (klein x)) (n i) ≤ 0
    rw [repr,lorentz_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr x.property.2).le (walls.out i x hx)
  intro side
  obtain ⟨base,hbase⟩ := walls.inside
  have strict (i) : lorentz base.val (n i) < 0 := by
    apply (walls.out i base (interior_subset hbase)).lt_of_ne
    intro eq
    have bd : base ∈ frontier K := by rw [walls.boundary]; exact mem_iUnion.mpr ⟨i,eq⟩
    exact bd.2 hbase
  let path (t : ℝ) := (1-t) • base.val + t • light w
  have hp : Continuous path := by unfold path; fun_prop
  have zero : path 0 = base.val := by simp [path]
  have one : path 1 = light w := by simp [path]
  let seg := Ico (0:ℝ) 1
  have neg (t) (ht : t ∈ seg) : lorentz (path t) (path t) < 0 := by
    have h1 := sub_pos.mpr ht.2
    have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.1 h1.le)
      ((light_sign base.property.1 hw).mp base.property.2).le
    unfold path
    rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap base.val _,lorentz_swap (light w) _,
      lorentz_add,lorentz_scale,lorentz_scale,lorentz_add,lorentz_scale,lorentz_scale,
      base.property.1,light_null hw,lorentz_swap base.val (light w)]
    linarith only [h2,sq_pos_of_pos h1]
  let factor (t : ℝ) := (√(-lorentz (path t) (path t)))⁻¹
  have pos (t) (ht : t ∈ seg) : 0 < factor t := inv_pos.mpr (sqrt_pos.mpr (neg_pos.mpr (neg t ht)))
  have unit (t) (ht : t ∈ seg) : lorentz (factor t • path t) (factor t • path t) = -1 := by
    rw [lorentz_scale,lorentz_swap (path t) _,lorentz_scale,← mul_assoc,← sq]
    unfold factor
    rw [inv_pow,sq_sqrt (neg_nonneg.mpr (neg t ht).le)]
    field_simp [(neg t ht).ne]
  have future (t) (ht : t ∈ seg) : 0 < path t 0 :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) base.property.2)
      (mul_nonneg ht.1 zero_le_one)
  let ray (t : seg) : H := ⟨_,unit t t.property,mul_pos (pos t t.property) (future t t.property)⟩
  have cont : Continuous ray := by
    have lc : Continuous (fun t : ℝ => lorentz (path t) (path t)) := by unfold lorentz; fun_prop
    apply Continuous.subtype_mk
    exact ((((lc.comp continuous_subtype_val).neg.sqrt).inv₀
      (fun t : seg => (sqrt_pos.mpr (neg_pos.mpr (neg t t.property))).ne')).smul
        (hp.comp continuous_subtype_val))
  have cover : range ray ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨t,rfl⟩
    by_cases h : ray t ∈ K
    · left
      by_contra hn
      have bd : ray t ∈ frontier K := ⟨subset_closure h,hn⟩
      rw [walls.boundary] at bd
      obtain ⟨i,hi⟩ := mem_iUnion.mp bd
      change lorentz (factor t • path t) (n i) = 0 at hi
      rw [lorentz_scale] at hi
      unfold path at hi
      rw [lorentz_add,lorentz_scale,lorentz_scale] at hi
      exact (mul_neg_of_pos_of_neg (pos t t.property) (add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (sub_pos.mpr t.property.2) (strict i))
        (mul_nonpos_of_nonneg_of_nonpos t.property.1 (side i)))).ne hi
    · exact Or.inr h
  have start : base ∈ range ray := by
    refine ⟨⟨0,le_rfl,zero_lt_one⟩,Subtype.ext ?_⟩
    change factor 0 • path 0 = base.val
    simp [factor,zero,base.property.1]
  letI : PreconnectedSpace seg := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  have all := (isPreconnected_range cont).subset_left_of_subset_union isOpen_interior
    walls.closed.isOpen_compl (disjoint_left.mpr fun _ hin hout => hout (interior_subset hin))
    cover ⟨base,start,hbase⟩
  have lim : Tendsto (fun t => direction (path t)) (𝓝[<] (1:ℝ)) (𝓝 w) := by
    have hc : ContinuousAt (fun t => direction (path t)) 1 := by
      have h0 : path 1 0 ≠ 0 := by rw [one]; exact one_ne_zero
      unfold direction
      fun_prop (disch := assumption)
    have eq : direction (path 1) = w := by
      rw [one]; funext j; fin_cases j <;> exact div_one _
    exact eq ▸ hc.continuousWithinAt
  refine ⟨mem_closure_of_tendsto lim ?_,hw⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with t ht ht0
  have hseg : t ∈ seg := ⟨le_of_lt ht0,ht⟩
  refine ⟨ray ⟨t,hseg⟩,interior_subset (all (mem_range_self _)),?_⟩
  funext j
  exact mul_div_mul_left _ _ (pos t hseg).ne'

end CFMP7.Descent.Rigidity.WallStep
