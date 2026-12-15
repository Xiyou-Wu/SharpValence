import Lean_Code.Foundations.Geometry.Concentric
import Lean_Code.Foundations.Geometry.Short
import Lean_Code.Foundations.Winding.Sectors

/-! R1 §5. A single ordered frame for the whole star of an inner edge.
The positive determinant gives the clockwise branch at every step. -/
namespace CFMP7.Winding
open Ball Spec Real
noncomputable section

theorem det4_mulVec (M : Mat4) (u v w z : V4) :
    det4 (M.mulVec u) (M.mulVec v) (M.mulVec w) (M.mulVec z) =
      det4 u v w z * M.det := by
  have he : Matrix.of ![M.mulVec u,M.mulVec v,M.mulVec w,M.mulVec z] =
      Matrix.of ![u,v,w,z] * M.transpose := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]
  unfold det4
  rw [he, Matrix.det_mul, Matrix.det_transpose]

variable {V : Type} {D : Ball.Complex V} {p : V → V3} {x y : V}

structure Axial (p : V → V3) (x y : V) (M : Mat4) : Prop where
  det : M.det = 1
  iso : ∀ a b, lorentz (M.mulVec a) (M.mulVec b) = lorentz a b
  align : Aligned (M.mulVec (normal (p x))) (M.mulVec (normal (p y)))
  time : 0 < M.mulVec (normal (p x)) 0

theorem axial_exists (hp : Representative D p) (hxy : inner D x y) :
    ∃ M, Axial p x y M := by
  have pos (i : V) : 0 < normal (p i) 0 :=
    div_pos zero_lt_one (sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  obtain ⟨M,hd,hf,hi,a,b,c,d,ht,hw,f⟩ :=
    ordered_axis (normal_unit (hp.1 x)) (normal_unit (hp.1 y))
      (axis_lower hp hxy) (add_pos (pos _) (pos _))
  have h (i : V) : lorentz (M.mulVec (normal (p i))) (M.mulVec (normal (p i))) = 1 :=
    (hi _ _).trans (normal_unit (hp.1 _))
  refine ⟨M,hd,hi,⟨h x,h y,⟨a,b,c,d⟩,⟨ht,hw⟩,f⟩,?_⟩
  have h₀ := h x
  have h₁ := h y
  simp [lorentz,a,b,c,d,← f] at h₀ h₁
  have e : M.mulVec (normal (p x)) 3 = -M.mulVec (normal (p y)) 3 := by
    nlinarith only [h₀,h₁,ht,hw]
  have H := hi (normal (p x)+normal (p y)) (Pi.single 0 1)
  rw [Matrix.mulVec_add,Matrix.mulVec_single_one] at H
  simp [lorentz,Matrix.col,a,b,c,d,e,← f] at H
  by_contra! hn
  nlinarith only [H,pos x,pos y,mul_nonpos_of_nonpos_of_nonneg hn hf.le]

variable {M : Mat4}

def rays (M : Mat4) (p : V → V3) (z : V) := rayOf (M.mulVec (normal (p z)))

theorem Axial.clockwise (h : Axial p x y M) {a b : V} (ha : 0 < A p ![x,y,a,b]) :
    (rays M p a).re * (rays M p b).im - (rays M p a).im * (rays M p b).re < 0 := by
  let n (i : V) := M.mulVec (normal (p i))
  have hd : 0 < det4 (n x) (n y) (n a) (n b) := by
    unfold n
    rw [det4_mulVec,h.det,mul_one]
    exact ha
  have al : Aligned (n x) (n y) := h.align
  obtain ⟨h0,h1,⟨a1,a2,b1,b2⟩,⟨h3,h4⟩,e⟩ := al
  simp [lorentz,a1,a2,b1,b2,← e] at h0 h1
  have he : n y 3 = -n x 3 := by nlinarith only [h0,h1,h3,h4]
  have u : n x = ![n x 0,0,0,n x 3] := by
    funext j
    fin_cases j <;> simp [a1,a2]
  have v : n y = ![n x 0,0,0,-n x 3] := by
    funext j
    fin_cases j <;> simp [b1,b2,he,e]
  rw [u,v,axis_det] at hd
  have hs : 0 < n x 0 := h.time
  exact neg_of_mul_pos_right hd (by nlinarith only [mul_pos hs h3])

theorem Axial.step (h : Axial p x y M) (hp : Representative D p) (hxy : inner D x y)
    {a b : V} (ha : 0 < A p ![x,y,a,b]) :
    -((rays M p b).arg : Angle) = -((rays M p a).arg : Angle) +
      (angleAt p ![x,y,a,b] : Angle) := by
  let n (i : V) := M.mulVec (normal (p i))
  have hr := h.clockwise ha
  have hu : rayOf (n a) ≠ 0 := by
    change rays M p a ≠ 0
    intro he
    simp [he] at hr
  have hv : rayOf (n b) ≠ 0 := by
    change rays M p b ≠ 0
    intro he
    simp [he] at hr
  have hn (i : V) : lorentz (n i) (n i) = 1 :=
    (h.iso _ _).trans (normal_unit (hp.1 _))
  have hl (i j : V) : -lorentz (n i) (n j) = X p i j := congrArg Neg.neg (h.iso _ _)
  have he : 1 < -lorentz (n x) (n y) := by rw [hl]; exact axis_lower hp hxy
  have hturn : |turn (n a) (n b)| = angleAt p ![x,y,a,b] := by
    have hh := (show Aligned (n x) (n y) from h.align).turn_abs he (hn a) (hn b)
    simp only [hl] at hh
    exact hh
  have he' : turn (n a) (n b) ≤ 0 := by
    change n a 1 * n b 2 - n a 2 * n b 1 < 0 at hr
    simp only [turn,if_pos hr]
    exact neg_nonpos.mpr (arccos_nonneg _)
  rw [← hturn, abs_of_nonpos he', Angle.coe_neg, turn_coe hu hv]
  change -((rayOf (n b)).arg : Angle) = -((rayOf (n a)).arg : Angle) + _
  abel

variable {k : ℕ}

def axialAngles (p : V → V3) (x y : V) (z : Fin (k+1) → V) (i : Fin k) :=
  angleAt p ![x,y,z i.castSucc,z i.succ]

theorem axial_loop (hp : Representative D p) (hxy : inner D x y)
    (z : Fin (k+1) → V) (hloop : z (Fin.last k) = z 0)
    (ha : ∀ i : Fin k, 0 < A p ![x,y,z i.castSucc,z i.succ]) :
    ((∑ i, axialAngles p x y z i : ℝ) : Angle) = 0 := by
  obtain ⟨M,hM⟩ := axial_exists hp hxy
  exact sector_loop (fun i => -((rays M p (z i)).arg : Angle))
    (fun i => hM.step hp hxy (ha i)) (by simp [hloop])

end
end CFMP7.Winding

