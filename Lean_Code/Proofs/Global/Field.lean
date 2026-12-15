import Lean_Code.Proofs.Global.Density

/-! Projective first variation in the interior. For a varying Gram matrix
with M = G⁻¹Ḡ/2 the projected linear vector field transports the density. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization Real
abbrev Mat := Matrix Idx Idx ℝ

def total (x : Vec) := ∑ i, x i
def image (M : Mat) (p : Param) := M.mulVec (point p)
def projected (M : Mat) (p : Param) (i : Fin 3) : ℝ :=
  image M p i.succ - point p i.succ * total (image M p)
def projectedD (M : Mat) (p : Param) (i : Fin 3) : ℝ :=
  M.mulVec (dir i) i.succ - total (image M p) - point p i.succ * total (M.mulVec (dir i))

private theorem sum_D_aux (M : Mat) (x : Vec) :
    (∑ i : Fin 3, (M.mulVec (dir i) i.succ - total (M.mulVec x) -
      x i.succ * total (M.mulVec (dir i)))) =
      M.trace - 4 * total (M.mulVec x) + (total x - 1) * (∑ j, M j 0) := by
  simp [total,Matrix.trace, Matrix.mulVec,dotProduct,dir, Fin.sum_univ_succ]
  ring

theorem sum_D (M : Mat) (p : Param) :
    ∑ i, projectedD M p i = M.trace - 4 * total (image M p) := by
  have h := sum_D_aux M (point p)
  rw [show total (point p) = 1 from point_total p,sub_self,zero_mul,add_zero] at h
  exact h

private theorem sum_F_aux (x y r : Vec) (hx : total x = 1) :
    (∑ i : Fin 3, (y i.succ - x i.succ * total y) * (∑ k, dir i k * r k)) =
    (∑ k, y k * r k) - total y * (∑ k, x k * r k) := by
  have he : x 0 = 1 - (x 1 + x 2 + x 3) := by
    change (∑ i, x i) = 1 at hx
    simp [Fin.sum_univ_succ] at hx
    linarith
  simp [total,Fin.sum_univ_succ,dir,he]
  ring

theorem sum_F (A : Realization.Gram) (M : Mat) (p : Param) :
    (∑ i, projected M p i * form A (dir i) (point p)) =
    form A (image M p) (point p) + total (image M p) * q A p := by
  rw [q,mul_neg,← sub_eq_add_neg]
  exact sum_F_aux (point p) (image M p) (row A (point p)) (point_total p)

theorem projected_deriv (M : Mat) (p : Param) (i : Fin 3) :
    HasDerivAt (fun z : ℝ => projected M (p + z • (Pi.single i 1 : Param)) i)
      (projectedD M p i) 0 := by
  let L := fun z : ℝ => p + z • (Pi.single i 1 : Param)
  have hc (j) : HasDerivAt (fun z => point (L z) j) (dir i j) 0 := by
    simp only [L,point_line]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (dir i j)).const_add (point p j))
  have hm (j) : HasDerivAt (fun z => image M (L z) j) (M.mulVec (dir i) j) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hc k).const_mul (M j k)
  have ht : HasDerivAt (fun z => total (image M (L z))) (total (M.mulVec (dir i))) 0 :=
    HasDerivAt.fun_sum fun k _ => hm k
  have hd : dir i i.succ = 1 := by fin_cases i <;> rfl
  have hh := (hm i.succ).sub ((hc i.succ).fun_mul ht)
  rw [hd,one_mul,show L 0 = p by simp [L], ← sub_sub] at hh
  exact hh

def field (A : Realization.Gram) (M : Mat) (p : Param) (i : Fin 3) :=
  density A p * projected M p i

def fieldD (A : Realization.Gram) (M : Mat) (p : Param) (i : Fin 3) :=
  density A p * (projectedD M p i + 4/q A p * (projected M p i * form A (dir i) (point p)))

theorem field_deriv (A : Realization.Gram) (M : Mat) {p : Param}
    (hp : p ∈ region A) (i : Fin 3) :
    HasDerivAt (fun z : ℝ => field A M (p + z • (Pi.single i 1 : Param)) i)
      (fieldD A M p i) 0 := by
  let L := fun z : ℝ => p + z • (Pi.single i 1 : Param)
  have h0 : L 0 = p := by simp [L]
  have hq : HasDerivAt (fun z => q A (L z)) (-(2 * form A (dir i) (point p))) 0 := by
    simp only [L,q,point_line]
    exact (form_line A _ _).neg
  have hd := (hasDerivAt_const (0:ℝ) (√(Frame.Δ (Frame.slots A)))).fun_div (hq.pow 2)
    (show (q A (L 0))^2 ≠ 0 by rw [h0]; exact (sq_pos_of_pos (q_pos A hp)).ne')
  convert hd.fun_mul (projected_deriv M p i) using 1
  simp only [ Pi.pow_apply,h0,zero_smul,add_zero,fieldD,density]
  have h := q_pos A hp
  field_simp
  ring

theorem divergence (A : Realization.Gram) (M : Mat) {p : Param} (hp : p ∈ region A) :
    (∑ i, fieldD A M p i) =
    density A p * (M.trace + 4 * form A (image M p) (point p) / q A p) := by
  simp only [fieldD,← Finset.mul_sum,Finset.sum_add_distrib,sum_D,sum_F]
  congr 1
  have h := q_pos A hp
  field_simp
  ring

end CFMPA.Density
