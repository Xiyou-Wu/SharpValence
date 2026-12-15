import Lean_Code.Proofs.Volume.HyperTriangle

/-! R2 Lemma 7.2. Geodesic triangles specified by their actual three
points, sorted by horizontal coordinate, with the lower endpoint first
among two points with the same abscissa. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory Arc

structure Vertex where
  x : ℝ
  y : ℝ
  pos : 0 < y

namespace Vertex
variable (A B : Vertex)

def mid := (B.x^2+B.y^2 - (A.x^2+A.y^2))/(2*(B.x-A.x))
def link : Arc :=
  ⟨mid A B,√((mid A B - A.x)^2 + A.y^2), by have h := A.pos; positivity⟩

@[simp] theorem left : (A.link B).height A.x = A.y := by
  have hp := A.pos
  simp only [link,height,sq_sqrt (by positivity : 0 ≤ (mid A B - A.x)^2 + A.y^2)]
  rw [add_sub_cancel_left,sqrt_sq hp.le]

theorem right (h : A.x < B.x) : (A.link B).height B.x = B.y := by
  have hp := A.pos
  have he : A.mid B * (2*(B.x-A.x)) = B.x^2+B.y^2 - (A.x^2+A.y^2) :=
    div_mul_cancel₀ _ (by have := sub_pos.mpr h; positivity)
  simp only [link,height,sq_sqrt (by positivity : 0 ≤ (mid A B - A.x)^2 + A.y^2)]
  rw [show (mid A B-A.x)^2+A.y^2-(mid A B-B.x)^2 = B.y^2 by linarith only [he],
    sqrt_sq B.pos.le]

end Vertex

inductive Triangle where
  | left (A B C : Vertex) (e : A.x = B.x) (h : A.y < B.y) (r : B.x < C.x)
  | right (A B C : Vertex) (e : B.x = C.x) (h : B.y < C.y) (r : A.x < B.x)
  | proper (A B C : Vertex) (ab : A.x < B.x) (bc : B.x < C.x)
      (nc : B.y ≠ (A.link C).height B.x)

namespace Triangle

def points : Triangle → Set (ℝ × ℝ)
  | .left A B C _ _ _ => band A.x C.x (A.link C) (B.link C)
  | .right A B C _ _ _ => band A.x B.x (A.link B) (A.link C)
  | .proper A B C _ _ _ => region A.x B.x C.x (A.link B) (B.link C) (A.link C)

def angle : Triangle → Fin 3 → ℝ
  | .left A B C _ _ _ => ![π/2 - (A.link C).incl A.x,π/2 + (B.link C).incl A.x,
      |(A.link C).incl C.x - (B.link C).incl C.x|]
  | .right A B C _ _ _ => ![|(A.link C).incl A.x - (A.link B).incl A.x|,
      π/2 + (A.link B).incl B.x,π/2 - (A.link C).incl B.x]
  | .proper A B C _ _ _ => angles A.x B.x C.x (A.link B) (B.link C) (A.link C)

theorem defect (t : Triangle) : area t.points = π - ∑ i, t.angle i := by
  cases t with
  | left A B C e h r =>
    have hac := e.trans_lt r
    have H := vertical_left (g:=A.link C) (h:=B.link C) hac (by simpa using A.pos)
      (by rw [A.right _ hac]; exact C.pos) (by rw [A.right _ hac,B.right _ r])
      (by rw [A.left,e,B.left]; exact h)
    simpa [angle,points,Fin.sum_univ_succ,add_assoc] using H
  | right A B C e h r =>
    have hac := r.trans_eq e
    have H := vertical_right (g:=A.link B) (h:=A.link C) r (by simpa using A.pos)
      (by rw [A.right _ r]; exact B.pos) (by simp)
      (by rw [A.right _ r,e,A.right _ hac]; exact h)
    simpa [angle,points,Fin.sum_univ_succ,add_assoc] using H
  | proper A B C ab bc nc =>
    exact triangle_area (g:=A.link B) (h:=B.link C) (k:=A.link C) ab bc
      (by simpa using A.pos) (by rw [A.right _ ab]; exact B.pos)
      (by rw [B.right _ bc]; exact C.pos) (by simp) (by rw [A.right _ ab,B.left])
      (by rw [A.right _ (ab.trans bc),B.right _ bc]) (by rw [A.right _ ab]; exact nc)

theorem signed (t : Triangle) (η : ℝ) :
    η * area t.points = π*η - ∑ i, η * t.angle i := by
  rw [defect,← Finset.mul_sum,mul_sub,mul_comm η π]

end Triangle
end CFMPA.HalfPlane
