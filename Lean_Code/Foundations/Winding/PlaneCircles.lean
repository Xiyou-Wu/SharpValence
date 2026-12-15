import Lean_Code.Foundations.Winding.PackingFrame

/-! R2. Convert an ordinary planar packing of tangent Euclidean disks with
oriented triangular faces into the required marked polyhedron. Only weak
pairwise separation is needed. A second tangency between non-neighbors is
excluded downstream by the support-cone argument. -/
namespace CFMP7.Winding
open Ball Spec
noncomputable section

structure PlaneCircle where
  x : ℝ
  y : ℝ
  r : ℝ
  pos : 0 < r

namespace PlaneCircle

def height (a : PlaneCircle) := a.x^2 + a.y^2 - a.r^2
def row (a : PlaneCircle) : V4 := ![1,a.x,a.y,a.height]
def raw (a : PlaneCircle) : V4 := ![1+a.height,2*a.x,2*a.y,a.height-1]
def normal (a : PlaneCircle) : V4 := (2*a.r)⁻¹ • a.raw

def gap (a b : PlaneCircle) :=
  (a.x-b.x)^2 + (a.y-b.y)^2 - (a.r+b.r)^2

def area (a b c : PlaneCircle) :=
  (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x)

def weight (a b c : PlaneCircle) :=
  a.r * (gap b c + 2*b.r*c.r) + b.r * (gap a c + 2*a.r*c.r)

def volume (a b c d : PlaneCircle) := det4 a.row b.row c.row d.row

theorem unit (a : PlaneCircle) : lorentz a.normal a.normal = 1 := by
  have ha := a.pos
  simp [normal,raw,height,lorentz]
  field_simp
  ring

theorem pair (a b : PlaneCircle) :
    lorentz a.normal b.normal = -1 - gap a b / (2*a.r*b.r) := by
  have ha := a.pos
  have hb := b.pos
  simp [normal,raw,height,lorentz,gap]
  field_simp
  ring

theorem positive_weight {a b c : PlaneCircle} (ha : 0 ≤ gap a c) (hb : 0 ≤ gap b c) :
    0 < weight a b c := by
  have hx := a.pos
  have hy := b.pos
  have hz := c.pos
  unfold weight
  positivity

theorem oriented_raw (a b c d : PlaneCircle) :
    det4 a.raw b.raw c.raw d.raw = 8 * volume a b c d := by
  let M : Ball.Mat4 := !![1,0,0,1;0,2,0,0;0,0,2,0;-1,0,0,1]
  have hM : M.det = 8 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three,M,Matrix.submatrix_apply,Fin.succAbove]
    ring
  have h (a : PlaneCircle) : a.raw = M.mulVec a.row := by
    ext i
    fin_cases i <;> simp [M,Matrix.mulVec,dotProduct,row,raw,Fin.sum_univ_succ]
    ring
  simp only [h,det4_mulVec,hM,volume]
  ring

theorem volume_formula (a b c d : PlaneCircle) : volume a b c d =
    area a b c * d.height - area a b d * c.height +
    area a c d * b.height - area b c d * a.height := by
  unfold volume det4
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three,row,Matrix.submatrix_apply,
    Fin.succAbove,area]
  ring

theorem volume_cycle (a b c d : PlaneCircle) : volume a b c d = volume b c a d := by
  simp only [volume_formula,area]
  ring

theorem area_cycle (a b c : PlaneCircle) : area a b c = area b c a := by
  unfold area
  ring

set_option maxHeartbeats 1500000 in
theorem edge_formula (a b c d : PlaneCircle) :
    (a.r+b.r)*volume a b c d =
      area a b c * weight a b d - area a b d * weight a b c +
        (area a c d*b.r-area b c d*a.r)*gap a b := by
  simp only [volume_formula,area,height,weight,gap]
  ring

set_option maxHeartbeats 1000000 in
theorem inside_formula (a b c d : PlaneCircle) :
    volume a b c d =
      -(area b c d * (gap a d + 2*a.r*d.r) +
        area c a d * (gap b d + 2*b.r*d.r) +
        area a b d * (gap c d + 2*c.r*d.r)) - area a b c * (2*d.r^2) := by
  simp only [volume_formula,area,height,gap]
  ring

variable {a b c d : PlaneCircle}

theorem outside (he : gap a b = 0) (hac : 0 ≤ gap a c) (hbc : 0 ≤ gap b c)
    (had : 0 ≤ gap a d) (hbd : 0 ≤ gap b d)
    (h : 0 < area a b c) (ho : area a b d ≤ 0) : 0 < volume a b c d := by
  apply pos_of_mul_pos_right _ (add_pos a.pos b.pos).le
  rw [edge_formula,he,mul_zero,add_zero]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg ho (positive_weight hac hbc).le).trans_lt
    (mul_pos h (positive_weight had hbd)))

theorem inside (had : 0 ≤ gap a d) (hbd : 0 ≤ gap b d) (hcd : 0 ≤ gap c d)
    (h : area a b c < 0) (ha : area b c d ≤ 0) (hb : area c a d ≤ 0)
    (hc : area a b d ≤ 0) : 0 < volume a b c d := by
  have hx := a.pos
  have hy := b.pos
  have hz := c.pos
  have hu := d.pos
  rw [inside_formula]
  apply sub_pos.mpr
  apply lt_of_lt_of_le (mul_neg_of_neg_of_pos h (by positivity))
  apply neg_nonneg.mpr
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (by positivity))
    (mul_nonpos_of_nonpos_of_nonneg hb (by positivity)))
    (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))

end PlaneCircle

open PlaneCircle

variable {V : Type} {D : Ball.Complex V} {p : V → PlaneCircle}

theorem Facet.opposite {x a b : V} (h : Facet D x a b) : rim D a b := by
  obtain ⟨⟨⟨hxa,hxb,hab,t,ht,⟨hx,ha⟩,hb⟩,u,⟨hu,⟨hux,hua⟩,hub⟩,he⟩,_⟩ := h
  exact ⟨x,⟨hab,hxa.symm,hxb.symm,t,ht,⟨ha,hb⟩,hx⟩,u,⟨hu,⟨hua,hub⟩,hux⟩,
    fun v hv => he v ⟨hv.1,⟨hv.2.2,hv.2.1.1⟩,hv.2.1.2⟩⟩

/-- Bounded faces are counterclockwise and have no other center strictly
inside. Clockwise faces enclose all centers, allowing boundary points. -/
def PlaneFace (a b c d : PlaneCircle) :=
  (0 < area a b c ∧ (area a b d ≤ 0 ∨ area b c d ≤ 0 ∨ area c a d ≤ 0)) ∨
  (area a b c < 0 ∧ area b c d ≤ 0 ∧ area c a d ≤ 0 ∧ area a b d ≤ 0)

structure PlanePacking (D : Ball.Complex V) (p : V → PlaneCircle) : Prop where
  separate : ∀ i j, i ≠ j → 0 ≤ gap (p i) (p j)
  tangent : ∀ i j, rim D i j → gap (p i) (p j) = 0
  faces : ∀ x a b, Facet D x a b → ∀ w, w ≠ x → w ≠ a → w ≠ b →
    PlaneFace (p x) (p a) (p b) (p w)

theorem PlanePacking.volume_pos (hp : PlanePacking D p) {x a b w : V} (hf : Facet D x a b)
    (hx : w ≠ x) (ha : w ≠ a) (hb : w ≠ b) : 0 < PlaneCircle.volume (p x) (p a) (p b) (p w) := by
  have xw := hp.separate x w hx.symm
  have aw := hp.separate a w ha.symm
  have bw := hp.separate b w hb.symm
  rcases hp.faces _ _ _ hf _ hx ha hb with ⟨h,h'⟩|⟨h,h1,h2,h3⟩
  · have xa := hp.tangent _ _ hf.left
    have xb := hp.tangent _ _ hf.right
    have ab := hp.tangent _ _ hf.opposite
    have bx : gap (p b) (p x) = 0 := by
      unfold gap at xb ⊢
      linarith only [xb]
    rcases h' with h'|h'|h'
    · exact outside xa xb.ge ab.ge xw aw h h'
    · rw [volume_cycle]
      rw [area_cycle] at h
      exact outside ab (hp.separate _ _ hf.1.1.1.symm) bx.ge aw bw h h'
    · rw [volume_cycle,volume_cycle (p a)]
      rw [area_cycle,area_cycle (p a)] at h
      exact outside bx (hp.separate _ _ hf.1.1.2.2.1.symm) xa.ge bw xw h h'
  exact inside xw aw bw h h1 h2 h3

theorem PlanePacking.frame (hp : PlanePacking D p) :
    CircleFrame D (fun i => (p i).normal) := by
  refine ⟨fun i => (p i).unit,?_,?_,?_⟩
  · intro i j h
    rw [pair]
    exact sub_le_self _ (div_nonneg (hp.separate i j h)
      (mul_pos (mul_pos (by norm_num) (p i).pos) (p j).pos).le)
  · intro i j h
    rw [pair,hp.tangent _ _ h,zero_div,sub_zero]
  · intro x a b hf w hx ha hb
    simp only [PlaneCircle.normal,det4_scale,oriented_raw]
    have hpos (i : V) : 0 < (2 * (p i).r)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (p i).pos)
    exact mul_pos (mul_pos (mul_pos (mul_pos (hpos x) (hpos a)) (hpos b)) (hpos w))
      (mul_pos (by norm_num) (hp.volume_pos hf hx ha hb))

theorem euclideanPacking_of_plane
    (h : ∀ (V : Type) [Fintype V] (D : Ball.Complex V), Qualified D → ∃ p, PlanePacking D p) :
    EuclideanPacking := by
  intro V _ D hd
  obtain ⟨p,hp⟩ := h V D hd
  exact hp.frame.mesh hd

end
end CFMP7.Winding
