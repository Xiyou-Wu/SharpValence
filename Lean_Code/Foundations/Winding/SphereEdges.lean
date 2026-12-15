import Lean_Code.Foundations.Shared.Ball

/-! R1 68–83. Reduction of Ball.Packing to centered, marked Euclidean
edge tangency and a weak adjacency property of convex polytope graphs. -/
namespace CFMP7.Winding
open Ball Spec Real
noncomputable section

def chord (x y : V3) (a b : ℝ) : V3 := fun i => a * x i + b * y i

theorem dot_flip (x y : V3) : dot x y = dot y x := by simp [dot, mul_comm]

theorem dot_chord (x y z : V3) (a b : ℝ) :
    dot (chord x y a b) z = a * dot x z + b * dot y z := by
  simp [dot, chord, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem dot_right (x y z : V3) (a b : ℝ) :
    dot z (chord x y a b) = a * dot z x + b * dot z y := by
  rw [dot_flip, dot_chord, dot_flip x z, dot_flip y z]

theorem unit_support {x y z : V3} (hz : 1 ≤ dot z z) (hx : dot z z ≤ dot z x)
    (hy : dot z z ≤ dot z y) : ∃ ξ, dot ξ ξ = 1 ∧ 1 ≤ dot ξ x ∧ 1 ≤ dot ξ y := by
  let d := √(dot z z)
  have he : d^2 = dot z z := sq_sqrt (by linarith)
  have hd : 1 ≤ d := by nlinarith [show 0 ≤ d from sqrt_nonneg _]
  have dp : 0 < d := by linarith
  refine ⟨chord z z d⁻¹ 0, ?_, ?_, ?_⟩
  · rw [dot_chord, dot_right, ← he]
    field_simp
    ring
  · rw [dot_chord, zero_mul, add_zero, inv_mul_eq_div, le_div_iff₀ dp]
    nlinarith
  · rw [dot_chord, zero_mul, add_zero, inv_mul_eq_div, le_div_iff₀ dp]
    nlinarith

/-- If the closed chord misses the open unit ball, its nearest point
supplies a common cap direction, including when that point is an endpoint. -/
theorem common_cap {x y : V3} (hx : 1 < dot x x) (hy : 1 < dot y y)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      1 ≤ dot (chord x y a b) (chord x y a b)) :
    ∃ ξ, dot ξ ξ = 1 ∧ 1 ≤ dot ξ x ∧ 1 ≤ dot ξ y := by
  by_cases hp : dot x x ≤ dot x y
  · exact unit_support hx.le le_rfl hp
  by_cases hq : dot y y ≤ dot x y
  · exact unit_support hy.le (by rw [dot_flip y x]; exact hq) le_rfl
  let d := (dot y y - dot x y) + (dot x x - dot x y)
  have hd : 0 < d := by unfold d; linarith
  let a := (dot y y - dot x y) / d
  let b := (dot x x - dot x y) / d
  have ha : 0 < a := div_pos (by linarith) hd
  have hb : 0 < b := div_pos (by linarith) hd
  have hs : a + b = 1 := by unfold a b; rw [← add_div]; exact div_self hd.ne'
  let z := chord x y a b
  have he : dot z x = dot z y := by
    unfold z a b
    rw [dot_chord, dot_chord, dot_flip y x]
    field_simp
    ring
  have hz : dot z z = dot z y := by
    change dot z (chord x y a b) = _
    rw [dot_right, he, ← add_mul, hs, one_mul]
  exact unit_support (h a b ha hb hs) (hz.trans he.symm).le hz.le

theorem x_formula {V : Type} (p : V → V3) (i j : V) :
    X p i j = (1 - dot (p i) (p j)) /
      (√(dot (p i) (p i)-1) * √(dot (p j) (p j)-1)) := by
  have h : dot (p i) (p j) =
      p i 0*p j 0 + (p i 1*p j 1 + p i 2*p j 2) := by simp [dot, Fin.sum_univ_succ]
  simp [X, normal, lorentz, Ball.lift, h, div_eq_mul_inv]
  ring

theorem chord_test {x y : V3} (hx : 1 < dot x x) (hy : 1 < dot y y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1)
    (h : dot (chord x y a b) (chord x y a b) < 1) :
    √(dot x x-1) * √(dot y y-1) < 1 - dot x y := by
  rw [dot_chord, dot_right, dot_right, dot_flip y x] at h
  have h1 := sq_sqrt (show 0 ≤ dot x x - 1 by linarith)
  have h2 := sq_sqrt (show 0 ≤ dot y y - 1 by linarith)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*a*b by positivity)
  linarith only [sq_nonneg (a*√(dot x x-1) - b*√(dot y y-1)), h,
    congrArg (fun r => a^2*r) h1, congrArg (fun r => b^2*r) h2, congrArg (·^2) hs]

def Tangent (x y r : V3) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧
    r = chord x y a b ∧ dot r x = 1 ∧ dot r y = 1

theorem tangent_test {x y r : V3} (hx : 1 < dot x x)
    (h : Tangent x y r) : 1 - dot x y = √(dot x x-1) * √(dot y y-1) := by
  obtain ⟨a,b,ha,hb,hs,rfl,h1,h2⟩ := h
  rw [dot_chord, dot_flip y x] at h1
  rw [dot_chord] at h2
  have e1 : a * (dot x x - 1) = b * (1 - dot x y) := by linarith
  have e2 : b * (dot y y - 1) = a * (1 - dot x y) := by linarith
  have hpos : 0 < 1 - dot x y :=
    pos_of_mul_pos_right (e1 ▸ mul_pos ha (sub_pos.mpr hx)) hb.le
  rw [← sqrt_mul (by linarith)]
  suffices (dot x x - 1) * (dot y y - 1) = (1 - dot x y)^2 by
    rw [this, sqrt_sq hpos.le]
  apply mul_left_cancel₀ (mul_pos ha hb).ne'
  rw [mul_mul_mul_comm a b, e1, e2]
  ring

theorem tangent_unique {x y r ξ : V3} (h : Tangent x y r)
    (hu : dot ξ ξ = 1) (hx : 1 ≤ dot ξ x) (hy : 1 ≤ dot ξ y) : ξ = r := by
  obtain ⟨a,b,ha,hb,hs,hr,h1,h2⟩ := h
  have hu' : dot r r = 1 := by
    conv_lhs => rhs; rw [hr]
    rw [dot_right,h1,h2]
    linarith
  have he : 1 ≤ dot ξ r := by rw [hr, dot_right]; nlinarith
  simp [dot, Fin.sum_univ_succ] at hu hu' he
  funext i
  fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (ξ 0 - r 0), sq_nonneg (ξ 1 - r 1), sq_nonneg (ξ 2 - r 2)]

variable {V : Type} {D : Ball.Complex V} {p : V → V3}

/-- Local convexity at a vertex, expressed by the edge cone spanning
the directions to all other vertices, with no global angle assumptions. -/
def EdgeCones (D : Ball.Complex V) (p : V → V3) :=
  ∀ x y, x ≠ y → ∃ (s : Finset V) (w : V → ℝ), s.Nonempty ∧
    (∀ i ∈ s, rim D x i ∧ 0 < w i) ∧
    ∀ j, p y j - p x j = ∑ i ∈ s, w i * (p i j - p x j)

theorem higher_neighbor (h : EdgeCones D p) {x y : V} (hne : x ≠ y) (ξ : V3)
    (hxy : dot ξ (p x) ≤ dot ξ (p y)) :
    ∃ z, rim D x z ∧ dot ξ (p x) ≤ dot ξ (p z) ∧
      (dot ξ (p x) < dot ξ (p y) → dot ξ (p x) < dot ξ (p z)) := by
  obtain ⟨s,w,hs,hw,he⟩ := h x y hne
  have heq : dot ξ (p y) - dot ξ (p x) =
      ∑ i ∈ s, w i * (dot ξ (p i) - dot ξ (p x)) := by
    unfold dot
    simp only [← Finset.sum_sub_distrib, ← mul_sub, he, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  obtain ⟨z,hz,hmax⟩ := s.exists_max_image (fun i => dot ξ (p i)) hs
  refine ⟨z, (hw _ hz).1, ?_, ?_⟩
  · by_contra! hlt
    have hneg : ∑ i ∈ s, w i * (dot ξ (p i) - dot ξ (p x)) < 0 :=
      Finset.sum_neg (fun i hi =>
        mul_neg_of_pos_of_neg (hw _ hi).2 (sub_neg.mpr ((hmax _ hi).trans_lt hlt))) hs
    linarith
  · intro hm
    by_contra! hle
    have hneg : ∑ i ∈ s, w i * (dot ξ (p i) - dot ξ (p x)) ≤ 0 :=
      Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw _ hi).2.le
        (sub_nonpos.mpr ((hmax _ hi).trans hle)))
    linarith

/-- A Euclidean representative with its marked supporting triangles and
distinct points of tangency. Distinctness is between unordered edges. -/
structure Mesh (D : Ball.Complex V) (p : V → V3) : Prop where
  exterior : ∀ x, 1 < dot (p x) (p x)
  sides : ∀ t ∈ D.blocks, ∀ x y z, oriented t x y z → outer D x y z →
    let side := fun w => det4 (Ball.lift (p x)) (Ball.lift (p y)) (Ball.lift (p z)) (Ball.lift w)
    0 < side 0 ∧ ∀ w, w ≠ x → w ≠ y → w ≠ z → 0 < side (p w)
  cone : EdgeCones D p
  tangent : ∀ x y, rim D x y → ∃ r, Tangent (p x) (p y) r
  distinct : ∀ x y u v r, rim D x y → rim D u v →
    Tangent (p x) (p y) r → Tangent (p u) (p v) r → u = x ∨ u = y

theorem Mesh.touch (h : Mesh D p) {x y : V} (hne : x ≠ y) {ξ : V3}
    (hu : dot ξ ξ = 1) (hx : 1 ≤ dot ξ (p x)) (hxy : dot ξ (p x) ≤ dot ξ (p y)) :
    dot ξ (p x) = dot ξ (p y) ∧ ∃ z, rim D x z ∧ Tangent (p x) (p z) ξ := by
  obtain ⟨z,hz,hl,hs⟩ := higher_neighbor h.cone hne ξ hxy
  obtain ⟨r,hr⟩ := h.tangent _ _ hz
  have he := tangent_unique hr hu hx (hx.trans hl)
  subst r
  refine ⟨?_, z, hz, hr⟩
  obtain ⟨_,_,_,_,_,_,h1,h2⟩ := hr
  exact hxy.eq_or_lt.resolve_right (fun hlt => by linarith [hs hlt])

theorem Mesh.rim_of_caps (h : Mesh D p) {x y : V} (hne : x ≠ y) {ξ : V3}
    (hu : dot ξ ξ = 1) (hx : 1 ≤ dot ξ (p x)) (hy : 1 ≤ dot ξ (p y)) : rim D x y := by
  have he : dot ξ (p x) = dot ξ (p y) := by
    rcases le_total (dot ξ (p x)) (dot ξ (p y)) with hle | hle
    · exact (h.touch hne hu hx hle).1
    · exact (h.touch hne.symm hu hy hle).1.symm
  obtain ⟨_, z, hz, h1⟩ := h.touch hne hu hx he.le
  obtain ⟨_, w, hw, h2⟩ := h.touch hne.symm hu hy he.ge
  have e := (h.distinct _ _ _ _ _ hz hw h1 h2).resolve_left hne.symm
  exact e.symm ▸ hz

theorem Mesh.representative (h : Mesh D p) : Representative D p := by
  refine ⟨h.exterior, ?_, h.sides⟩
  intro i j hij
  have hx := h.exterior i
  have hy := h.exterior j
  have hd := mul_pos (sqrt_pos.mpr (sub_pos.mpr hx)) (sqrt_pos.mpr (sub_pos.mpr hy))
  rw [x_formula]
  split
  · rename_i he
    obtain ⟨r,hr⟩ := h.tangent i j he
    rw [tangent_test hx hr, div_self hd.ne']
  · rename_i he
    rw [lt_div_iff₀ hd, one_mul]
    by_contra hle
    obtain ⟨ξ,hu,h1,h2⟩ := common_cap hx hy (fun a b ha hb hs =>
      le_of_not_gt fun hh => hle (chord_test hx hy ha hb hs hh))
    exact he (h.rim_of_caps hij hu h1 h2)

def EuclideanPacking : Prop :=
  ∀ (V : Type) [Fintype V] (D : Ball.Complex V), Qualified D → ∃ p, Mesh D p

theorem packing_of_euclidean (h : EuclideanPacking) : Packing := by
  intro V _ D hd
  obtain ⟨p,hp⟩ := h V D hd
  exact ⟨p,hp.representative⟩

end
end CFMP7.Winding
