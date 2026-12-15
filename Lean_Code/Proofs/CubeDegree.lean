import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Discrete Poincaré–Miranda in dimension three via a telescoping
cubical flux. A face carries x times the circulation of y dz. -/
noncomputable section
namespace CFMPA.Brouwer
open Finset
abbrev C := Fin 3 → ℝ
abbrev Grid := ℕ → ℕ → ℕ → C

def loop (a b c d : C) :=
  a 1 * (b 2 - a 2) + b 1 * (d 2 - b 2) - a 1 * (c 2 - a 2) - c 1 * (d 2 - c 2)
def flux (a b c d : C) := a 0 * loop a b c d
def div (a b c d e f g h : C) :=
  flux b d f h - flux a c e g - (flux c d g h - flux a b e f) + (flux e f g h - flux a b c d)

theorem const_div (a b c d e f g h : C) (r : Fin 3)
    (hb : b r = a r) (hc : c r = a r) (hd : d r = a r) (he : e r = a r)
    (hf : f r = a r) (hg : g r = a r) (hh : h r = a r) :
    div a b c d e f g h = 0 := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl <;>
    simp only [div,flux,loop,hb,hc,hd,he,hf,hg,hh] <;> ring

def dx (f : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) := f (i+1) j k - f i j k
def dy (f : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) := f i (j+1) k - f i j k
def dz (f : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) := f i j (k+1) - f i j k
def total (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, f i j k

theorem tx (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    total n (dx f) = ∑ j ∈ range n, ∑ k ∈ range n, (f n j k - f 0 j k) := by
  unfold total dx
  simp only [sum_sub_distrib]
  simpa only [sum_sub_distrib] using sum_range_sub (fun i => ∑ j ∈ range n, ∑ k ∈ range n, f i j k) n

theorem ty (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    total n (dy f) = ∑ i ∈ range n, ∑ k ∈ range n, (f i n k - f i 0 k) := by
  unfold total dy
  apply sum_congr rfl
  intro i _
  simpa only [sum_sub_distrib] using sum_range_sub (fun j => ∑ k ∈ range n, f i j k) n

theorem tz (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    total n (dz f) = ∑ i ∈ range n, ∑ j ∈ range n, (f i j n - f i j 0) := by
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_range_sub (f i j) n

variable (q : Grid) (n : ℕ)
def sideX (i j k : ℕ) := flux (q i j k) (q i (j+1) k) (q i j (k+1)) (q i (j+1) (k+1))
def sideY (i j k : ℕ) := flux (q i j k) (q (i+1) j k) (q i j (k+1)) (q (i+1) j (k+1))
def sideZ (i j k : ℕ) := flux (q i j k) (q (i+1) j k) (q i (j+1) k) (q (i+1) (j+1) k)
def charge (i j k : ℕ) := dx (sideX q) i j k - dy (sideY q) i j k + dz (sideZ q) i j k

structure Sides : Prop where
  x0 : ∀ j k, q 0 j k 0 = 0
  x1 : ∀ j k, q n j k 0 = 1
  y0 : ∀ i k, q i 0 k 1 = 0
  y1 : ∀ i k, q i n k 1 = 1
  z0 : ∀ i j, q i j 0 2 = 0
  z1 : ∀ i j, q i j n 2 = 1

theorem side_x_total (h : Sides q n) : total n (dx (sideX q)) = 1 := by
  let B := fun j k => q n j k 1 * (q n j (k+1) 2 - q n j k 2)
  let A := fun j k => q n j k 1 * (q n (j+1) k 2 - q n j k 2)
  have he (j k) : sideX q n j k - sideX q 0 j k =
      (B (j+1) k - B j k) - (A j (k+1) - A j k) := by
    simp [sideX,flux,loop,B,A,h.x1,h.x0]
    ring
  rw [tx]
  simp only [he,sum_sub_distrib]
  rw [← sum_sub_distrib,← sum_sub_distrib (f := fun i => ∑ j ∈ range n, A i (j+1))]
  rw [sum_range_sub (fun j => ∑ k ∈ range n, B j k)]
  have ha (j) : (∑ k ∈ range n, A j (k+1)) - (∑ k ∈ range n, A j k) = 0 := by
    rw [← sum_sub_distrib,sum_range_sub]
    simp [A,h.z1,h.z0]
  simp only [ha,sum_const_zero,sub_zero]
  have hb (k) : B n k = q n n (k+1) 2 - q n n k 2 := by simp [B,h.y1]
  have hz (k) : B 0 k = 0 := by simp [B,h.y0]
  simp only [hb,hz,sum_const_zero,sub_zero]
  rw [sum_range_sub (fun k => q n n k 2),h.z1,h.z0,sub_zero]

theorem total_charge (h : Sides q n) : total n (charge q) = 1 := by
  have ey : total n (dy (sideY q)) = 0 := by
    rw [ty]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro k _
    simp [sideY,flux,loop,h.y1,h.y0]
  have ez : total n (dz (sideZ q)) = 0 := by
    rw [tz]
    simp [sideZ,flux,loop,h.z0,h.z1]
  rw [show total n (charge q) =
      total n (dx (sideX q)) - total n (dy (sideY q)) + total n (dz (sideZ q)) by
        simp only [total,charge,sum_add_distrib,sum_sub_distrib],side_x_total q n h,ey,ez]
  ring

end CFMPA.Brouwer
