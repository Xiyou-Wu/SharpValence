import Lean_Code.Foundations.Annulus.Packing
import Lean_Code.Foundations.Winding.Handoff

/-! R1 §4, common concentric chart. Radius is normalized to one at
the inner wall. The integral packing estimate is used only on the
original vertex set; choices of paths play no role in this estimate. -/
namespace CFMP7.Annulus
open Ball Real Metric Finset
open Winding (away rayOf)
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V} {n : V → Spec.V4}
  {p : V → V3} {R : Frames} {a : Pair}

structure Chart (D : Ball.Complex V) (v : Tet V) (n : V → Spec.V4) where
  H : ℝ
  pos : 0 < H
  outer : Finset V
  members : ∀ i, i ∈ outer ↔ away v i
  c : V → ℂ
  r : V → ℝ
  leftRay : rayOf (n (v 0)) = 0
  rightRay : rayOf (n (v 1)) = 0
  center : ∀ i ∈ outer, c i = ↑(r i) * rayOf (n i)
  radius : ∀ i ∈ outer, 0 < r i
  bounds : ∀ i ∈ outer, 1 ≤ ‖c i‖ - r i ∧ ‖c i‖ + r i ≤ exp H
  touch : ∀ x y, rim D x y → ∃ z : ℂ, z ≠ 0 ∧
    ∀ i, i = x ∨ i = y →
      (i = v 0 → log ‖z‖ = 0) ∧ (i = v 1 → log ‖z‖ = H) ∧
      (i ∈ outer → z ∈ closedBall (c i) (r i))
  area : ∑ i ∈ outer, diskIntegral (c i) (r i) ≤ 2*π*H

def rayWidth (n : V → Spec.V4) (i : V) := Annulus.width ‖rayOf (n i)‖ 1

omit [DecidableEq V] in
theorem rayWidth_eq : rayWidth (transformed p R a) = Ball.width p R a := by
  ext i
  simp [rayWidth, Annulus.width, Ball.width, rayOf, Complex.norm_def, Complex.normSq_apply, sq]

namespace Chart
variable (C : Chart D v n)

def middle (i : V) : ℝ :=
  if i = v 0 then 0 else if i = v 1 then C.H else
  (log (‖C.c i‖ - C.r i) + log (‖C.c i‖ + C.r i))/2

def gap (j : Fin 4) :=
  |C.middle (waist v j).1 - C.middle (waist v j).2| -
    rayWidth n (waist v j).1/2 - rayWidth n (waist v j).2/2

omit [DecidableEq V] in
theorem small {i : V} (hi : i ∈ C.outer) : C.r i < ‖C.c i‖ := by linarith [(C.bounds i hi).1]

omit [DecidableEq V] in
theorem width_eq_disk {i : V} (hi : i ∈ C.outer) :
    rayWidth n i = Annulus.width ‖C.c i‖ (C.r i) := by
  have hr := C.radius i hi
  rw [C.center i hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  unfold rayWidth Annulus.width
  rw [show C.r i * ‖rayOf (n i)‖ + C.r i = C.r i * (‖rayOf (n i)‖ + 1) by ring,
    show C.r i * ‖rayOf (n i)‖ - C.r i = C.r i * (‖rayOf (n i)‖ - 1) by ring,
    mul_div_mul_left _ _ hr.ne']

omit [DecidableEq V] in
include C in
theorem left_width : rayWidth n (v 0) = 0 := by simp [rayWidth, Annulus.width, C.leftRay]
omit [DecidableEq V] in
include C in
theorem right_width : rayWidth n (v 1) = 0 := by simp [rayWidth, Annulus.width, C.rightRay]

omit [DecidableEq V] in
include C in
theorem nonneg (i : V) : 0 ≤ rayWidth n i := by
  by_cases hx : i = v 0
  · rw [hx, C.left_width]
  by_cases hy : i = v 1
  · rw [hy, C.right_width]
  have hi := (C.members i).mpr ⟨hx,hy⟩
  rw [C.width_eq_disk hi]
  exact width_nonneg (C.radius i hi).le (C.small hi)

theorem endpoints {i : V} (hi : i ∈ C.outer) :
    C.middle i - rayWidth n i/2 = log (‖C.c i‖-C.r i) ∧
    C.middle i + rayWidth n i/2 = log (‖C.c i‖+C.r i) := by
  obtain ⟨hx,hy⟩ := (C.members i).mp hi
  rw [C.width_eq_disk hi, width_eq (C.radius i hi).le (C.small hi), middle,
    if_neg hx, if_neg hy]
  constructor <;> ring

theorem contained {i : V} (hi : i ∈ C.outer) :
    0 ≤ C.middle i - rayWidth n i/2 ∧ C.middle i + rayWidth n i/2 ≤ C.H := by
  rw [(C.endpoints hi).1, (C.endpoints hi).2]
  exact ⟨log_nonneg (C.bounds i hi).1, by
    have := log_le_log (by linarith [C.radius i hi, norm_nonneg (C.c i)]) (C.bounds i hi).2
    rwa [log_exp] at this⟩

private theorem touch_bound {i : V} {z : ℂ}
    (ht : (i = v 0 → log ‖z‖ = 0) ∧ (i = v 1 → log ‖z‖ = C.H) ∧
      (i ∈ C.outer → z ∈ closedBall (C.c i) (C.r i))) :
    |C.middle i - log ‖z‖| ≤ rayWidth n i/2 := by
  by_cases hx : i = v 0
  · rw [ht.1 hx, hx]
    simp [middle, C.left_width]
  by_cases hy : i = v 1
  · rw [ht.2.1 hy, middle, if_neg hx, if_pos hy, hy, C.right_width]
    simp
  have hi := (C.members i).mpr ⟨hx,hy⟩
  have ⟨hl,hu⟩ := radial_interval (C.radius i hi).le (C.small hi) (ht.2.2 hi)
  have ⟨ha,hb⟩ := C.endpoints hi
  rw [abs_le]
  constructor <;> linarith

theorem radial (x y : V) (h : rim D x y) :
    |C.middle x-C.middle y| ≤ rayWidth n x/2 + rayWidth n y/2 := by
  obtain ⟨z,_,hz⟩ := C.touch x y h
  have hx := C.touch_bound (hz x (Or.inl rfl))
  have hy := C.touch_bound (hz y (Or.inr rfl))
  rw [abs_sub_comm] at hy
  exact le_trans (abs_sub_le _ _ _) (add_le_add hx hy)

omit [DecidableEq V] in
private theorem local_offset {i : V} {z : ℂ} (hi : i ∈ C.outer) (hz : z ≠ 0)
    (ht : z ∈ closedBall (C.c i) (C.r i)) :
    0 < (z / rayOf (n i)).re ∧ |Winding.offset (n i) z| ≤ alpha (rayWidth n i) := by
  have ho := Annulus.offset (C.radius i hi).le (C.small hi) ht
  have ho' : |(z / rayOf (n i)).arg| ≤ alpha (Annulus.width ‖C.c i‖ (C.r i)) := by
    conv_lhs at ho => rw [C.center i hi, show z / (↑(C.r i)*rayOf (n i)) =
      ↑((C.r i)⁻¹) * (z / rayOf (n i)) by
        rw [Complex.ofReal_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
      Complex.arg_real_mul _ (inv_pos.mpr (C.radius i hi))]
    exact ho
  have hc : rayOf (n i) ≠ 0 := by
    intro he
    have h := C.small hi
    rw [C.center i hi, he, mul_zero, norm_zero] at h
    linarith [C.radius i hi]
  have h' := lt_of_le_of_lt ho' (arctan_lt_pi_div_two _)
  rw [Complex.abs_arg_lt_pi_div_two_iff] at h'
  rw [C.width_eq_disk hi]
  exact ⟨h'.resolve_right (div_ne_zero hz hc),ho'⟩

omit [DecidableEq V] in
include C in
theorem angular (x y : V) (h : rim D x y) (hx : away v x) (hy : away v y) :
    |turn (n x) (n y)| ≤ alpha (rayWidth n x) + alpha (rayWidth n y) := by
  obtain ⟨z,hz,ht⟩ := C.touch x y h
  have hxi := (C.members x).mpr hx
  have hyi := (C.members y).mpr hy
  have ⟨px,tx⟩ := C.local_offset hxi hz ((ht x (Or.inl rfl)).2.2 hxi)
  have ⟨py,ty⟩ := C.local_offset hyi hz ((ht y (Or.inr rfl)).2.2 hyi)
  rw [Winding.short_turn hz px py]
  exact le_trans (abs_sub _ _) (add_le_add tx ty)

theorem controls (hi : Function.Injective v) :
    Contacts D v n (rayWidth n) C.middle C.H C.gap :=
  ⟨by simp [middle], by simp [middle,hi.ne (by decide : (1:Fin 4) ≠ 0)],
    C.left_width,C.right_width,C.nonneg,fun _ => rfl,C.radial,C.angular⟩

theorem sum_gap (hi : Function.Injective v) :
    ∑ k, C.gap k = 2*C.H-rayWidth n (v 2)-rayWidth n (v 3) := by
  have hh := C.controls hi
  have ht (i : Fin 4) (h : i ≠ 0) (h' : i ≠ 1) :
      0 ≤ C.middle (v i) ∧ C.middle (v i) ≤ C.H := by
    obtain ⟨hl,hu⟩ := C.contained ((C.members _).mpr ⟨hi.ne h,hi.ne h'⟩)
    constructor <;> linarith [C.nonneg (v i)]
  have h2 := ht 2 (by decide) (by decide)
  have h3 := ht 3 (by decide) (by decide)
  simp [Fin.sum_univ_succ, gap, waist, hh.lower, hh.upper, hh.leftWidth, hh.rightWidth,
    abs_of_nonneg h2.1,abs_of_nonneg h3.1,abs_of_nonneg (sub_nonneg.mpr h2.2),
    abs_of_nonneg (sub_nonneg.mpr h3.2)]
  ring

theorem packed_valid {f : Split V} (hv : Valid D v f) (hi : Function.Injective v) :
    packed (inserted f) (rayWidth n) (rayWidth n ∘ f.x) (rayWidth n ∘ f.y)
      C.H (rayWidth n (v 2)) (rayWidth n (v 3)) :=
  packed_of_total hv hi C.members (total_of_disk_integrals
    (fun i h => ⟨(C.radius i h).le,C.small h⟩) (fun _ => C.width_eq_disk) C.area)

end Chart
end
end CFMP7.Annulus
