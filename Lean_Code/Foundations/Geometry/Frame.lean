import Lean_Code.Foundations.Geometry.Metric
import Lean_Code.Foundations.Geometry.Limit
import Lean_Code.Foundations.Shared.Chart

/-! R1 §6. An explicit continuous Lorentz frame. Its time axis lies
    in the span of the first edge, avoiding a separate choice of boosts.
    The whole truncated piece lies in the future sheet. -/
noncomputable section
namespace CFMP7.Frame
open Realization Spec Gram Real
open scoped Topology
open Filter

abbrev Readout := Fin 6 → ℝ
def slots (A : Realization.Gram) : Readout :=
  ![edge A 0 1,edge A 0 2,edge A 0 3,edge A 1 2,edge A 1 3,edge A 2 3]

def S (q : Readout) := q 0 ^ 2 - 1
def D (q : Readout) := face (q 0) (q 1) (q 3)
def E (q : Readout) := face (q 0) (q 2) (q 4)
def P (q : Readout) := num (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)
def Δ (q : Readout) := delta (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)

def coords (q : Readout) (x : Vec) : V4 :=
  ![(S q*x 1 + (q 0*q 1+q 3)*x 2 + (q 0*q 2+q 4)*x 3) / √(S q),
    x 0-q 0*x 1-q 1*x 2-q 2*x 3,
    (D q*x 2 + P q*x 3) / √(S q * D q),
    √(Δ q / D q) * x 3]

def linear (q : Readout) : Vec →ₗ[ℝ] V4 where
  toFun := coords q
  map_add' x y := by
    funext j
    fin_cases j <;> simp [coords] <;> ring
  map_smul' t x := by
    funext j
    fin_cases j <;> simp [coords] <;> ring

variable {A : Realization.Gram} {q : Readout}

theorem S_pos (h : 1 < q 0) : 0 < S q := by unfold S; nlinarith only [h]

theorem D_pos (h : ∀ i, 1 < q i) : 0 < D q :=
  face_pos (h 0).le (h 1).le (h 3).le

theorem slots_pos (A : Realization.Gram) : ∀ i, 1 < slots A i := by
  intro i
  fin_cases i <;> simp [slots] <;> exact edge_gt_one _ (by decide)

theorem coords_injective (h : ∀ i, 1 < q i) (hΔ : 0 < Δ q) :
    Function.Injective (coords q) := by
  have hs := S_pos (h 0)
  have hd := D_pos h
  have hx3 := (Real.sqrt_pos.mpr (div_pos hΔ hd)).ne'
  have hx2 := (Real.sqrt_pos.mpr (mul_pos hs hd)).ne'
  have hx1 := (Real.sqrt_pos.mpr hs).ne'
  intro x y heq
  have e3 := congrFun heq 3
  have e2 := congrFun heq 2
  have e1 := congrFun heq 1
  have e0 := congrFun heq 0
  simp [coords] at e0 e1 e2 e3
  have z3 : x 3 = y 3 := e3.resolve_right hx3
  rw [z3] at e2
  have z2 : x 2 = y 2 := mul_left_cancel₀ hd.ne'
    (add_right_cancel ((div_left_inj' hx2).mp e2))
  rw [z2, z3] at e0
  have z1 : x 1 = y 1 := mul_left_cancel₀ hs.ne'
    (add_right_cancel (add_right_cancel ((div_left_inj' hx1).mp e0)))
  rw [z1,z2,z3] at e1
  have z0 : x 0 = y 0 := by linarith only [e1]
  funext k
  fin_cases k <;> first | exact z0 | exact z1 | exact z2 | exact z3

private theorem completion (A : Realization.Gram) (x : Vec) :
    let q := slots A
    S q * form A x x =
      S q * (x 0-q 0*x 1-q 1*x 2-q 2*x 3)^2 -
        (S q*x 1+(q 0*q 1+q 3)*x 2+(q 0*q 2+q 4)*x 3)^2 +
      (D q * (x 2)^2 + 2*P q * x 2 * x 3 + E q * (x 3)^2) := by
  simp [form, row, matrix_entries A, matrix, Fin.sum_univ_succ, Idx, face, num, S,D,P,E,slots]
  ring

private theorem scale_identity {s d t n e : ℝ} (hs : 0 < s) (hd : 0 < d) (ht : 0 < t)
    (hg : d*e-n^2 = s*t) (u v w z qf : ℝ)
    (h : s*qf = s*v^2-u^2 + (d*w^2+2*n*w*z+e*z^2)) :
    -(u / √s * (u / √s)) + v*v +
      (d*w+n*z)/√(s*d) * ((d*w+n*z)/√(s*d)) + √(t/d)*z*(√(t/d)*z) = qf := by
  rw [← pow_two, div_pow, Real.sq_sqrt hs.le,
    ← pow_two ((d*w+n*z)/√(s*d)), div_pow, Real.sq_sqrt (mul_pos hs hd).le,
    ← pow_two (√(t/d)*z), mul_pow, Real.sq_sqrt (div_pos ht hd).le]
  field_simp
  linarith only [congrArg (fun r : ℝ => r*d) h, congrArg (fun r : ℝ => r*z^2) hg]

theorem coords_square (h : Ordinary A) (x : Vec) :
    lorentz (coords (slots A) x) (coords (slots A) x) = form A x x := by
  let q := slots A
  exact scale_identity (S_pos (slots_pos A 0)) (D_pos (slots_pos A)) (show 0 < Δ q from h)
    (gram (q 0) (q 1) (q 2) (q 3) (q 4) (q 5))
    (S q*x 1 + (q 0*q 1+q 3)*x 2 + (q 0*q 2+q 4)*x 3)
    (x 0-q 0*x 1-q 1*x 2-q 2*x 3) (x 2) (x 3) _ (completion A x)

theorem lorentz_sub (x y : V4) :
    lorentz (x-y) (x-y) = lorentz x x + lorentz y y - 2*lorentz x y := by
  simp only [lorentz, Pi.sub_apply]
  ring

theorem coords_form (h : Ordinary A) (x y : Vec) :
    lorentz (coords (slots A) x) (coords (slots A) y) = form A x y := by
  have hsub : coords (slots A) (x-y) = coords (slots A) x - coords (slots A) y :=
    map_sub (linear (slots A)) x y
  have H := coords_square h (x-y)
  rw [hsub, lorentz_sub, coords_square h, coords_square h, form_difference] at H
  linarith only [H]

def embed (A : Realization.Gram) (x : Piece A) : V4 :=
  coords (slots A) (normalize A x.val)

theorem future (h : Ordinary A) (x : Piece A) : 0 < embed A x 0 := by
  change 0 < time A (normalize A x.val) / √(S (slots A))
  apply div_pos _ (Real.sqrt_pos.mpr (S_pos (slots_pos A 0)))
  have ht := time_pos h x.property
  have hp := Real.sqrt_pos.mpr (neg_pos.mpr (timelike x.property))
  have he : time A (normalize A x.val) =
      (Real.sqrt (-form A x.val x.val))⁻¹ * time A x.val := by
    simp only [Realization.normalize,time,scale]
    ring
  rw [he]
  exact mul_pos (inv_pos.mpr hp) ht

theorem hyperboloid (h : Ordinary A) (x : Piece A) :
    lorentz (embed A x) (embed A x) = -1 ∧ 0 < embed A x 0 :=
  ⟨(coords_square h _).trans (normalized_unit x.property), future h x⟩

theorem embedded_dist (h : Ordinary A) (x y : Piece A) :
    -lorentz (embed A x) (embed A y) = distCosh A x.val y.val :=
  congrArg Neg.neg (coords_form h _ _)

theorem embedded_injective (h : Ordinary A) : Function.Injective (embed A) := by
  intro x y heq
  apply Subtype.ext
  by_contra hn
  have ht := distCosh_gt_one h x.property y.property hn
  rw [← embedded_dist h, heq, embedded_dist h, distCosh_self y.property] at ht
  exact ht.false

end CFMP7.Frame


