import Lean_Code.Foundations.Winding.PunctureArc

/-! R2. Around an edge midpoint, two incident triangle sectors give
semicircles for an affine complex detector with signed off-edge mass. -/
namespace CFMP7.Winding.Puncture
open Real Ball Set Filter
open scoped unitInterval Topology Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z w : V}

def point (x y z : V) (a b c : ℝ) (i : V) :=
  (if i = x then a else 0) + (if i = y then b else 0) + (if i = z then c else 0)

def mid (x y : V) := point x y x (1/2) (1/2) 0

def arc (x y z : V) (u : I × I) :=
  let r := (u.1:ℝ)/4
  let t := π*(u.2:ℝ)
  point x y z ((1-r*sin t+r*cos t)/2) ((1-r*sin t-r*cos t)/2) (r*sin t)

theorem arc_mem (h : face D x y z) (u : I × I) : arc x y z u ∈ body D := by
  let r := (u.1:ℝ)/4
  let t := π*(u.2:ℝ)
  have hr : 0 ≤ r := div_nonneg u.1.property.1 (by norm_num)
  have ht : 0 ≤ t := mul_nonneg pi_pos.le u.2.property.1
  have ht' : t ≤ π := mul_le_of_le_one_right pi_pos.le u.2.property.2
  have hr' : r ≤ 1/4 := div_le_div_of_nonneg_right u.1.property.2 (by norm_num)
  have hp := mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi ht ht')
  have ha : 0 ≤ (1-r*sin t+r*cos t)/2 := by
    linarith only [hr',mul_le_mul_of_nonneg_left (sin_le_one t) hr,
      mul_le_mul_of_nonneg_left (neg_one_le_cos t) hr]
  have hb : 0 ≤ (1-r*sin t-r*cos t)/2 := by
    linarith only [hr',mul_le_mul_of_nonneg_left (sin_le_one t) hr,
      mul_le_mul_of_nonneg_left (cos_le_one t) hr]
  change point x y z ((1-r*sin t+r*cos t)/2) ((1-r*sin t-r*cos t)/2) (r*sin t) ∈ _
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold point
    split_ifs <;> linarith
  · simp [point,Finset.sum_add_distrib]
    ring
  obtain ⟨_,_,_,s,hs,⟨hx,hy⟩,hz⟩ := h
  refine ⟨s,hs,fun i hi => ?_⟩
  by_contra hn
  have h1 : i ≠ x := fun e => hn (e.symm ▸ hx)
  have h2 : i ≠ y := fun e => hn (e.symm ▸ hy)
  have h3 : i ≠ z := fun e => hn (e.symm ▸ hz)
  simp [point,h1,h2,h3] at hi

omit [Fintype V] in
theorem arc_zero (x y z : V) (t : I) : arc x y z (0,t) = mid x y := by
  funext i
  simp [arc,mid,point]

omit [Fintype V] in
theorem arc_common (x y z w : V) (r t : I) (ht : t = 0 ∨ t = 1) :
    arc x y z (r,t) = arc x y w (r,t) := by
  funext i
  rcases ht with rfl|rfl <;> simp [arc,point]

def path (h : face D x y z) (u : I × I) : ↥(body D) := ⟨_,arc_mem h u⟩

theorem path_cont (h : face D x y z) : Continuous (path h) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  unfold arc point
  split_ifs <;> fun_prop

def detector (x y : V) (signs : V → ℝ) (u : ↥(body D)) : ℂ :=
  ⟨u.val x-u.val y,∑ i, u.val i * signs i⟩

theorem detector_cont (D : Ball.Complex V) (x y : V) (signs : V → ℝ) :
    Continuous (detector (D := D) x y signs) := by
  have he (u : ↥(body D)) :
      detector x y signs u = ((u.val x-u.val y : ℝ) : ℂ) +
        ((∑ i, u.val i * signs i : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [detector]
  rw [funext he]
  have hv (i : V) : Continuous (fun u : ↥(body D) => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp ((hv x).sub (hv y))).add
    ((Complex.continuous_ofReal.comp (continuous_finset_sum _ (fun i _ =>
      (hv i).mul continuous_const))).mul continuous_const)

theorem dot_point (x y z : V) (a b c : ℝ) (signs : V → ℝ) :
    ∑ i, point x y z a b c i * signs i = a * signs x + b * signs y + c * signs z := by
  simp [point,add_mul,Finset.sum_add_distrib,ite_mul]

variable {f : V → ℝ}

theorem arc_value (h : face D x y z) (hx : f x = 0) (hy : f y = 0)
    (u : I × I) :
    detector x y f (path h u) =
      ⟨(u.1:ℝ)/4*cos (π*u.2), (u.1:ℝ)/4*sin (π*u.2)*f z⟩ := by
  apply Complex.ext
  · simp [detector,path,arc,point,h.1,h.1.symm,h.2.1,h.2.2.1]
    ring
  simp [detector,path,arc,dot_point,hx,hy]

theorem arc_upper (h : face D x y z) (hx : f x = 0) (hy : f y = 0)
    (hz : f z = 1) (u : I × I) :
    detector x y f (path h u) = value ((u.1:ℝ)/4) (π*u.2) := by
  rw [arc_value h hx hy,hz]
  apply Complex.ext <;> simp [value,-Complex.ofReal_sin,-Complex.ofReal_cos]

theorem arc_lower (h : face D x y z) (hx : f x = 0) (hy : f y = 0)
    (hz : f z = -1) (u : I × I) :
    detector x y f (path h u) = value ((u.1:ℝ)/4) (-(π*u.2)) := by
  rw [arc_value h hx hy,hz]
  apply Complex.ext <;> simp [value,-Complex.ofReal_sin,-Complex.ofReal_cos]

theorem positive_near {P : I → Prop} (h : ∀ᶠ u in 𝓝 (0:I), P u) :
    ∃ u : I, 0 < (u:ℝ) ∧ P u := by
  let g (t : ℝ) : I := ⟨max 0 (min 1 t),le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩
  have hc : Continuous g := by unfold g; fun_prop
  have hg : g 0 = 0 := Subtype.ext (by simp [g])
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), P (g t) :=
    ((hc.tendsto 0).eventually (by simpa [hg] using h : ∀ᶠ u in 𝓝 (g 0), P u)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (he.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  exact ⟨g t,lt_max_of_lt_right (lt_min zero_lt_one ht'),ht⟩

def center (h : face D x y z) : ↥(body D) :=
  ⟨mid x y,(arc_zero x y z 0) ▸ arc_mem h (0,0)⟩

theorem center_zero (h : face D x y z) (hx : f x = 0) (hy : f y = 0) :
    detector x y f (center h) = 0 := by
  apply Complex.ext
  · simp [detector,center,mid,point,h.1,h.1.symm]
  simp [detector,center,mid,dot_point,hx,hy]

theorem edge_obstruction (h : Qualified D) (hz : face D x y z) (hw : face D x y w)
    (hx : f x = 0) (hy : f y = 0) (hp : f z = 1) (hm : f w = -1)
    (hn : ∀ᶠ u in 𝓝 (center hz), u ≠ center hz → detector x y f u ≠ 0) : False := by
  obtain ⟨e⟩ := h.1
  apply arc_block e (detector_cont _ _ _ _) (center_zero hz hx hy) hn
  intro s hs
  have ht := near_arcs (x := center hz) (path_cont hz) (fun t => Subtype.ext (arc_zero x y z t)) hs
  have hb := near_arcs (x := center hz) (path_cont hw) (fun t => Subtype.ext (arc_zero x y w t)) hs
  obtain ⟨r,hr,ht',hb'⟩ := positive_near (ht.and hb)
  refine ⟨(r:ℝ)/4,fun t => path hz (r,t),fun t => path hw (r,t),by positivity,
    (path_cont hz).comp (continuous_const.prodMk continuous_id),
    (path_cont hw).comp (continuous_const.prodMk continuous_id),
    Subtype.ext (arc_common x y z w r 0 (Or.inl rfl)),
    Subtype.ext (arc_common x y z w r 1 (Or.inr rfl)),fun t => ?_⟩
  exact ⟨ht' t,hb' t,arc_upper hz hx hy hp _,arc_lower hw hx hy hm _⟩

end
end CFMP7.Winding.Puncture
