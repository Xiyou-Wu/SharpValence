import Lean_Code.Foundations.Geometry.Block

/-! R1 §6. Lorentz signature and the marked block.
    The time coordinate below results from Gaussian elimination on the
    first two normals. No upper length bound is imposed. -/
noncomputable section
namespace CFMP7.Realization
open CFMP7.Gram

variable {A : Gram} {x y : Vec} {i j : Idx}

/-- Unnormalized time coordinate of the orthogonal decomposition. -/
def time (A : Gram) (x : Vec) : ℝ :=
  (edge A 0 1 ^ 2 - 1) * x 1 +
    (edge A 0 1 * edge A 0 2 + edge A 1 2) * x 2 +
    (edge A 0 1 * edge A 0 3 + edge A 1 3) * x 3

theorem time_sub_scale (A : Gram) (x y : Vec) (t : ℝ) :
    time A (x - scale t y) = time A x - t * time A y := by
  simp only [time, Pi.sub_apply, scale]
  ring

private theorem completion {a b c d e f : ℝ}
    (hm : A.g = fun i j => matrix a b c d e f i j) (x : Vec) :
    (a^2-1) * form A x x =
      (a^2-1) * (x 0-a*x 1-b*x 2-c*x 3)^2 -
        ((a^2-1)*x 1+(a*b+d)*x 2+(a*c+e)*x 3)^2 +
      (face a b d * (x 2)^2 + 2*num a b c d e f * x 2 * x 3 + face a c e * (x 3)^2) := by
  simp [form, row, hm, matrix, Fin.sum_univ_succ, Idx, face, num]
  ring

private theorem binary_psd {D E N u v : ℝ} (hd : 0 < D) (hw : 0 < D*E-N^2)
    (h : D*u^2 + 2*N*u*v + E*v^2 ≤ 0) : u = 0 ∧ v = 0 := by
  have hh : (D*u + N*v)^2 + (D*E - N^2) * v^2 ≤ 0 := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos hd.le h]
  have hv : v = 0 := by
    by_contra hn
    linarith only [sq_nonneg (D*u + N*v), mul_pos hw (sq_pos_of_ne_zero hn), hh]
  refine ⟨?_, hv⟩
  subst v
  by_contra hn
  linarith only [h, mul_pos hd (sq_pos_of_ne_zero hn)]

private theorem kernel_pos_aux {a b c d e f : ℝ}
    (hm : A.g = fun i j => matrix a b c d e f i j)
    (ha : 1 < a) (hb : 1 ≤ b) (hd : 1 ≤ d) (hΔ : 0 < delta a b c d e f)
    (x : Vec) (ht : (a^2-1)*x 1+(a*b+d)*x 2+(a*c+e)*x 3 = 0)
    (hne : x ≠ 0) : 0 < form A x x := by
  have hs : 0 < a^2-1 := by nlinarith only [ha]
  have hw := mul_pos hs hΔ
  rw [← gram] at hw
  have heq := completion hm x
  rw [ht] at heq
  by_contra! h
  have hh := mul_nonpos_of_nonneg_of_nonpos hs.le h
  obtain ⟨h2,h3⟩ := binary_psd (u := x 2) (v := x 3) (face_pos ha.le hb hd) hw
    (by linarith only [hh, heq, mul_nonneg hs.le (sq_nonneg (x 0-a*x 1-b*x 2-c*x 3))])
  rw [h2, h3, mul_zero, mul_zero, add_zero, add_zero] at ht
  have h1 := (mul_eq_zero.mp ht).resolve_left hs.ne'
  rw [h1,h2,h3] at heq
  have h0 : x 0 = 0 := by
    by_contra hn
    linarith only [hh, heq, mul_pos hs (sq_pos_of_ne_zero hn)]
  apply hne
  funext k
  fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3

theorem signature_witness (h : Ordinary A) :
    (∀ x : Vec, time A x = 0 → x ≠ 0 → 0 < form A x x) ∧
      ∃ y : Vec, Block A y ∧ form A y y < 0 := by
  have hc := (corner_mem A (show (0 : Idx) ≠ 1 by decide)).1
  refine ⟨?_, _, hc, timelike hc⟩
  exact kernel_pos_aux (matrix_entries A) (edge_gt_one A (by decide))
    (edge_gt_one A (by decide)).le (edge_gt_one A (by decide)).le h

theorem time_pos (h : Ordinary A) (hx : Block A x) : 0 < time A x := by
  have ha := edge_gt_one A (show (0 : Idx) ≠ 1 by decide)
  have hs : 0 < edge A 0 1 ^ 2 - 1 := by nlinarith only [ha]
  have hp (i j : Idx) (ne : i ≠ j) : 0 < edge A i j := zero_lt_one.trans (edge_gt_one A ne)
  have ht : 0 ≤ time A x := by
    unfold time
    exact add_nonneg (add_nonneg (mul_nonneg hs.le (hx.nonneg _))
      (mul_nonneg (add_pos (mul_pos (hp _ _ (by decide)) (hp _ _ (by decide)))
        (hp _ _ (by decide))).le (hx.nonneg _)))
      (mul_nonneg (add_pos (mul_pos (hp _ _ (by decide)) (hp _ _ (by decide)))
        (hp _ _ (by decide))).le (hx.nonneg _))
  refine ht.lt_of_ne fun heq => ?_
  have hne : x ≠ 0 := by
    intro x0
    have := hx.total
    simp [x0] at this
  exact (timelike hx).not_ge ((signature_witness h).1 x heq.symm hne).le

theorem distCosh_gt_one (h : Ordinary A) (hx : Block A x) (hy : Block A y) (ne : x ≠ y) :
    1 < distCosh A x y := by
  let t := time A x / time A y
  have ht : 0 < t := div_pos (time_pos h hx) (time_pos h hy)
  have hz : time A (x - scale t y) = 0 := by
    unfold t
    rw [time_sub_scale, div_mul_cancel₀ _ (time_pos h hy).ne', sub_self]
  have hne : x - scale t y ≠ 0 := by
    intro hf
    have he := sub_eq_zero.mp hf
    have hsum := congrArg (fun z : Vec => ∑ i, z i) he
    simp [scale, ← Finset.mul_sum, hx.total, hy.total] at hsum
    have ht1 : t = 1 := by linarith only [hsum]
    apply ne
    rw [he, ht1]
    funext j
    simp [scale]
  have hh := (signature_witness h).1 _ hz hne
  rw [form_difference, form_scale, form_symm A x (scale t y), show form A (scale t y) x = t * form A x y by
    rw [form_symm A x y]; simp [form, scale, Finset.mul_sum, mul_assoc]] at hh
  have hp := neg_pos.mpr (timelike hx)
  have hq := neg_pos.mpr (timelike hy)
  have ha := sq_nonneg (Real.sqrt (-form A x x) - t * Real.sqrt (-form A y y))
  rw [sub_sq, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le] at ha
  have hn := mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hq)
  unfold distCosh normalize
  rw [form_scale, ← mul_inv, mul_comm _ (form A x y), ← div_eq_mul_inv,
      ← neg_div, one_lt_div hn]
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [ha, hh]

/- Normal calculation adapted from CFMP8.Realization. -/
def Outward (A : Gram) (i : Idx) (n : Vec) : Prop :=
  0 < form A n n ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : Vec, form A x n = -c * x i

def interiorAngle (A : Gram) (n p : Vec) : ℝ :=
  Real.arccos (-form A n p / Real.sqrt (form A n n * form A p p))

theorem polar_orthogonal {n : Vec} (hn : Outward A i n) (ne : j ≠ i) :
    row A n j = 0 := by
  obtain ⟨_, c, _, hc⟩ := hn
  have eq := hc (fun k => if k = j then 1 else 0)
  simpa [form, ite_mul, Ne.symm ne] using eq

variable {a b c d e f : ℝ}

private theorem complement_rows
    (hm : A.g = fun i j => matrix a b c d e f i j) :
    let u : Vec := ![-(b+a*d), -(d+a*b), a^2-1, 0]
    let v : Vec := ![-(c+a*e), -(e+a*c), 0, a^2-1]
    row A u = ![0, 0, face a b d, num a b c d e f] ∧
      row A v = ![0, 0, num a b c d e f, face a c e] := by
  constructor <;> funext k <;> fin_cases k <;>
    simp [row, hm, matrix, Fin.sum_univ_succ, face, num, Idx] <;> ring

private theorem normal_formula {u v : Vec} {D E N s : ℝ}
    (ru : row A u = ![0,0,D,N]) (rv : row A v = ![0,0,N,E])
    (u₂ : u 2 = s) (u₃ : u 3 = 0) (v₂ : v 2 = 0) (v₃ : v 3 = s)
    (hs : 0 < s) (hd : 0 < D) (he : 0 < E) (hw : 0 < D*E-N^2) :
    ∃ n p, Outward A 2 n ∧ Outward A 3 p ∧
      interiorAngle A n p = Real.arccos (N / Real.sqrt (D*E)) := by
  let w := D*E-N^2
  let n := scale N v - scale E u
  let p := scale N u - scale D v
  have rn (x : Vec) : form A x n = -w * x 2 := by
    simp [form, n, row_sub, row_scale, ru, rv, Fin.sum_univ_succ, Idx, w]
    ring
  have rp (x : Vec) : form A x p = -w * x 3 := by
    simp [form, p, row_sub, row_scale, ru, rv, Fin.sum_univ_succ, Idx, w]
    ring
  have nn : form A n n = E*(w*s) := by
    rw [rn]
    simp only [n, Pi.sub_apply, scale, u₂, v₂]
    ring
  have pp : form A p p = D*(w*s) := by
    rw [rp]
    simp only [p, Pi.sub_apply, scale, u₃, v₃]
    ring
  have np : -form A n p = N*(w*s) := by
    rw [rp]
    simp only [n, Pi.sub_apply, scale, u₃, v₃]
    ring
  have hp : 0 < w*s := mul_pos hw hs
  refine ⟨n, p, ⟨nn.symm ▸ mul_pos he hp, w, hw, rn⟩,
    ⟨pp.symm ▸ mul_pos hd hp, w, hw, rp⟩, ?_⟩
  rw [interiorAngle, np, nn, pp, show E*(w*s)*(D*(w*s)) = (w*s)^2*(D*E) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le, mul_comm N,
      mul_div_mul_left _ _ hp.ne']

theorem normal_angle (h : Ordinary A) :
    ∃ n p, Outward A 2 n ∧ Outward A 3 p ∧
      interiorAngle A n p = angle (edge A 0 1) (edge A 0 2) (edge A 0 3)
        (edge A 1 2) (edge A 1 3) (edge A 2 3) := by
  have ha := edge_gt_one A (show (0 : Idx) ≠ 1 by decide)
  have hs : 0 < edge A 0 1 ^ 2 - 1 := by nlinarith only [ha]
  obtain ⟨ru,rv⟩ := complement_rows (matrix_entries A)
  exact normal_formula ru rv rfl rfl rfl rfl hs
    (face_pos ha.le (edge_gt_one A (by decide)).le (edge_gt_one A (by decide)).le)
    (face_pos ha.le (edge_gt_one A (by decide)).le (edge_gt_one A (by decide)).le)
    (by rw [gram]; exact mul_pos hs h)

variable {T E : Type} {P : Pairing T} (r : EdgeMap P E) (X : E → ℝ) (hp : ∀ e, 1 < X e)

theorem realized_angles (t : T) (hb : Ordinary (gramOf r X hp t)) :
    let B := gramOf r X hp t
    let q := fun i j => X (r.read t i j)
    ∃ n p, Outward B 2 n ∧ Outward B 3 p ∧
      interiorAngle B n p = angle (q 0 1) (q 0 2) (q 0 3) (q 1 2) (q 1 3) (q 2 3) := by
  simpa only [edge_gramOf r X hp t (show (0 : Idx) ≠ 1 by decide),
    edge_gramOf r X hp t (show (0 : Idx) ≠ 2 by decide),
    edge_gramOf r X hp t (show (0 : Idx) ≠ 3 by decide),
    edge_gramOf r X hp t (show (1 : Idx) ≠ 2 by decide),
    edge_gramOf r X hp t (show (1 : Idx) ≠ 3 by decide),
    edge_gramOf r X hp t (show (2 : Idx) ≠ 3 by decide)] using normal_angle hb

end CFMP7.Realization


