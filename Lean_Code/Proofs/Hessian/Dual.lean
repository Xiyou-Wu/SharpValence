import Lean_Code.Proofs.Hessian.Cube
import Lean_Code.Proofs.Volume.Det

/-! R2 §10: the dual cosine law and its two mixed derivatives.
The squared denominator identities avoid matrix-inversion differentiation. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global CFMP7.Gram
open CFMPA.Volume (cof detC)

def dual (x y u v p q : ℝ) :=
  num x y v u p q / √(face x y u * face x v p)

theorem dual_law {x y u v p q : ℝ} (hx : 0 < 1-x^2) (hy : 0 < 1-y^2) (hv : 0 < 1-v^2) :
    law (law x y u) (law x v p) (law y v q) = dual x y u v p q := by
  unfold dual
  change law ((x*y+u)/√((1-x^2)*(1-y^2))) ((x*v+p)/√((1-x^2)*(1-v^2))) ((y*v+q)/√((1-y^2)*(1-v^2))) = _
  rw [law_scaled _ _ _ hx hy hv,
    show (1-x^2)*(1-y^2)-(x*y+u)^2 = -face x y u by unfold face; ring,
    show (1-x^2)*(1-v^2)-(x*v+p)^2 = -face x v p by unfold face; ring,
    neg_mul_neg]
  unfold num
  ring

theorem dual_recover {β : Six} (h : β ∈ cube) (i : Fin 6) :
    let c := fun j => cos (β (Slot.perm (Flags.pick i) j))
    recover β i = dual (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  have hs (j : Fin 6) : 0 < 1 - cos (β j)^2 := by
    rw [← Real.sin_sq]
    exact sq_pos_of_pos (sin_pos_of_pos_of_lt_pi (h j).1 ((h j).2.trans (by linarith [pi_pos])))
  dsimp only
  rw [base_zero, ← dual_law (hs _) (hs _) (hs _)]
  rfl

theorem dual_gram (x y u v p q : ℝ) :
    (num x y v u p q)^2 - face x y u * face x v p = (1-x^2) * detC x y u v p q := by
  unfold num face detC delta
  ring

theorem dual_sinh {x y u v p q : ℝ} (hs : 0 < 1-x^2)
    (hD : 0 < face x y u) (hE : 0 < face x v p) (ht : 0 < detC x y u v p q) :
    √((dual x y u v p q)^2 - 1) =
      √(1-x^2) * √(detC x y u v p q) / √(face x y u * face x v p) := by
  have hq := mul_pos hD hE
  rw [dual, div_pow, Real.sq_sqrt hq.le, ← div_self hq.ne', ← sub_div, dual_gram,
    Real.sqrt_div (mul_pos hs ht).le, Real.sqrt_mul hs.le, div_self hq.ne']

private theorem simp_adj {D E N s t n u L : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hs : 0 < s) (ht : 0 < t)
    (hL : N*u - n*D = s*L) :
    (√s * √t / √(D*E))⁻¹ *
      ((n * √(D*E) - N * (2*u*E / (2*√(D*E)))) /
      (√(D*E))^2) = -(√s / √t * (L / D)) := by
  have hq := mul_pos hD hE
  have hs' := Real.sqrt_pos.mpr hs
  have hq' := Real.sqrt_pos.mpr hq
  have ht' := Real.sqrt_pos.mpr ht
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hs.le, Real.sq_sqrt hq.le]
  grind

theorem dual_adj {x y u v p q : ℝ} (hs : 0 < 1-x^2)
    (hD : 0 < face x y u) (hE : 0 < face x v p) (ht : 0 < detC x y u v p q)
    (h : 1 < dual x y u v p q) :
    HasDerivAt (fun z => arcosh (dual x z u v p q))
      (-(√(1-x^2) / √(detC x y u v p q) * cof x y u v p q)) y := by
  have hN : HasDerivAt (fun z => num x z v u p q) (v+x*p) y := by
    convert (((((hasDerivAt_id' y).mul_const v).add_const (u*p)).add
      ((((hasDerivAt_id' y).mul_const p).add_const (v*u)).const_mul x)).sub_const
        ((x^2-1)*q)) using 1
    ring
  have hF : HasDerivAt (fun z => face x z u) (2*(y+x*u)) y := by
    convert (((((hasDerivAt_id' y).pow 2).const_add (x^2-1)).add_const (u^2)).add
      (((hasDerivAt_id' y).const_mul (2*x)).mul_const u)) using 1
    ring
  have hq := mul_pos hD hE
  have hv := hN.div ((hF.mul_const (face x v p)).sqrt hq.ne') (sqrt_pos.mpr hq).ne'
  have he := (Real.hasDerivAt_arcosh h).comp y hv
  rw [dual_sinh hs hD hE ht] at he
  have hL : num x y v u p q * (y+x*u) - (v+x*p)*face x y u =
      (1-x^2)*((y+x*u)*q+(x+y*u)*p+(1-u^2)*v) := by unfold num face; ring
  rw [cof, ← simp_adj hD hE hs ht hL]
  exact he

theorem dual_opp {x y u v p q : ℝ} (hs : 0 < 1-x^2)
    (hD : 0 < face x y u) (hE : 0 < face x v p) (ht : 0 < detC x y u v p q)
    (h : 1 < dual x y u v p q) :
    HasDerivAt (fun z => arcosh (dual x y u v p z))
      (√(1-x^2) / √(detC x y u v p q)) q := by
  have hv : HasDerivAt (fun z => dual x y u v p z)
      ((1-x^2) / √(face x y u * face x v p)) q := by
    unfold dual num
    convert ((((hasDerivAt_id' q).const_mul (x^2-1)).const_sub
      (y*v+u*p+x*(y*p+v*u))).div_const (√(face x y u * face x v p))) using 1
    ring
  have he := (Real.hasDerivAt_arcosh h).comp q hv
  rw [dual_sinh hs hD hE ht] at he
  convert he using 1
  have hq := sqrt_pos.mpr (mul_pos hD hE)
  have ht' := sqrt_pos.mpr ht
  have hs' := sqrt_pos.mpr hs
  field_simp
  nlinarith only [Real.sq_sqrt hs.le]

end CFMPA.Hessian
