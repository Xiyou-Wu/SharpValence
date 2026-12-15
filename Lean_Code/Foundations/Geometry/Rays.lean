import Lean_Code.Foundations.Geometry.Packing

/-! R1 (7) in the very same concentric chart as the winding and flow.
    The absolute value of a single signed ray increment gives the
    ordinary dihedral angle. We never principalize an entire path. -/
noncomputable section
namespace CFMP7.Ball
open Spec Gram Real

variable {u v : V4}

structure Aligned (u v : V4) : Prop where
  hu : lorentz u u = 1
  hv : lorentz v v = 1
  axial : u 1 = 0 ∧ u 2 = 0 ∧ v 1 = 0 ∧ v 2 = 0
  opp : 0 < u 3 ∧ v 3 < 0
  eq : u 0 = v 0

def xy (x y : V4) := x 1*y 1 + x 2*y 2

theorem Aligned.project (h : Aligned u v) (x y : V4) :
    num (-lorentz u v) (-lorentz u x) (-lorentz u y)
      (-lorentz v x) (-lorentz v y) (-lorentz x y) =
    ((-lorentz u v)^2-1) * xy x y := by
  obtain ⟨hu,hv,⟨a,b,c,d⟩,⟨p,q⟩,t⟩ := h
  simp [lorentz,a,b,c,d,← t] at hu hv
  have z : v 3 = -u 3 := by nlinarith only [hu,hv,p,q]
  have h1 : 2*(1 + -lorentz u v)*u 0^2 = (-lorentz u v)^2-1 := by
    have H : 1 + 2*u 0^2 = -lorentz u v := by
      simp [lorentz,a,b,c,d,← t,z]
      linarith only [hu]
    rw [← H]
    ring
  have h2 : 2*(-lorentz u v - 1)*u 3^2 = (-lorentz u v)^2-1 := by
    have H : 2*u 3^2 - 1 = -lorentz u v := by
      simp [lorentz,a,b,c,d,← t,z]
      linarith only [hu]
    rw [← H]
    ring
  unfold num xy
  have A (w : V4) : -lorentz u w = u 0*w 0-u 3*w 3 := by
    simp [lorentz,a,b]
    ring
  have B (w : V4) : -lorentz v w = u 0*w 0+u 3*w 3 := by
    simp [lorentz,c,d,← t,z]
    ring
  rw [A x,A y,B x,B y]
  rw [show lorentz x y = -(x 0*y 0)+x 1*y 1+x 2*y 2+x 3*y 3 from rfl]
  linarith only [congrArg (fun r : ℝ => r*x 0*y 0) h1,
    congrArg (fun r : ℝ => r*x 3*y 3) h2]

theorem Aligned.face (h : Aligned u v) {x : V4} (hx : lorentz x x = 1) :
    Gram.face (-lorentz u v) (-lorentz u x) (-lorentz v x) =
    ((-lorentz u v)^2-1) * (x 1^2+x 2^2) := by
  have r := h.project x x
  rw [hx] at r
  unfold Gram.face
  unfold xy num at r
  linarith only [r]

theorem Aligned.turn_abs (h : Aligned u v) (ha : 1 < -lorentz u v) {x y : V4}
    (hx : lorentz x x = 1) (hy : lorentz y y = 1) :
    |turn x y| = angle (-lorentz u v) (-lorentz u x) (-lorentz u y)
      (-lorentz v x) (-lorentz v y) (-lorentz x y) := by
  have hs : 0 < (-lorentz u v)^2-1 := by nlinarith only [ha]
  unfold angle
  rw [h.project, h.face hx, h.face hy, mul_mul_mul_comm, ← pow_two,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le, mul_div_mul_left _ _ hs.ne']
  unfold turn xy
  split_ifs <;> simp only [abs_neg,abs_of_nonneg (Real.arccos_nonneg _)]

theorem turn_eq {V : Type} {D : Complex V} {p : V → V3}
    {R : Frames} {t : Tet V} (h : Representative D p) (hr : Concentric D t p R)
    (a : Pair) (hi : Inside D t a.1) (ha : 1 < X p (axes t a 0) (axes t a 1)) :
    let n := transformed p R a
    let s := axes t a
    |turn (n (s 2)) (n (s 3))| = angleAt p s := by
  let n := transformed p R a
  let s := axes t a
  obtain ⟨_,_,iso,hc,hp,hn,he⟩ := hr a hi
  have hu (i : Fin 4) : lorentz (n (s i)) (n (s i)) = 1 :=
    (iso _ _).trans (normal_unit (h.1 _))
  have hl (i j : Fin 4) : -lorentz (n (s i)) (n (s j)) = X p (s i) (s j) :=
    congrArg Neg.neg (iso _ _)
  have align : Aligned (n (s 0)) (n (s 1)) :=
    ⟨hu 0, hu 1, ⟨(hc 0).1,(hc 0).2,hc 1⟩, ⟨hp,hn⟩, he⟩
  have eq := align.turn_abs ((hl 0 1).symm ▸ ha) (hu 2) (hu 3)
  simp only [hl] at eq
  exact eq

end CFMP7.Ball
