import Lean_Code.Proofs.Family.Gap
import Mathlib.Analysis.Real.Pi.Bounds

/-! R2 §11. Volume windows, minimality from a complexity bound and
recovery of both parameters from the normalized minimum. -/
noncomputable section
namespace CFMPA.Family
open CFMPA.Global CFMPA.Volume CFMPA.Change CFMP7 CFMP7.Spec Real
variable {n : ℕ} [NeZero n] {v : ℝ} {j : ℕ}

theorem gap_window (hn : 2 ≤ n) (hj : j ≤ n) (v : ℝ) :
    0 < 3*(n:ℝ)*v - value n j (2*v) ∧
      3*(n:ℝ)*v - value n j (2*v) < 27*π^2/(65*n) := by
  obtain ⟨w,rfl⟩ := weight_exists hj
  letI : Fintype (Edge (pairing w)) := Fintype.ofEquiv Bool (twoEdges w).symm
  obtain ⟨L,h,_⟩ := family_main w hn
  have E := geometry_equations _ h
  rw [actual w (2*v) E]
  exact ⟨sub_pos.mpr (upper w hn v E),family_gap w hn v E⟩

theorem window (hn : 2 ≤ n) (hj : j ≤ n) (hv : 2.06 ≤ v) :
    (3*(n:ℝ)-1)*v < value n j (2*v) ∧ value n j (2*v) < 3*(n:ℝ)*v := by
  obtain ⟨a,b⟩ := gap_window hn hj v
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have K : 27*π^2/(65*(n:ℝ)) ≤ 27*π^2/130 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have J : 27*π^2/130 < 2.06 := by
    nlinarith only [sq_lt_sq' (show -(3.1416:ℝ) < π by linarith [pi_pos]) pi_lt_d4]
  exact ⟨by linarith,sub_pos.mp a⟩

theorem minimal (hn : 2 ≤ n) (hj : j ≤ n) (hv : 2.06 ≤ v)
    {c : ℕ} (hc : c ≤ 3*n) (hV : value n j (2*v) ≤ c*v) : c = 3*n := by
  apply minimal_of_gap (by linarith : 0 < v) hc hV
  push_cast
  linarith only [(window hn hj hv).1]

theorem weight_strict (hn : 2 ≤ n) (hj : j ≤ n) {i : ℕ} (hi : i < j) (b : ℝ) :
    value n i b < value n j b := by
  apply increasing (attained hn (hi.le.trans hj) b) (attained hn hj b)
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hi) two_pos

variable {m : ℕ} [NeZero m] {i : ℕ}

theorem size_strict (hn : 2 ≤ n) (hj : j ≤ n) (hm : 2 ≤ m)
    (hi : i ≤ m) (hv : 2.06 ≤ v) (h : n < m) :
    value n j (2*v) < value m i (2*v) := by
  have he : (n:ℝ)+1 ≤ m := by exact_mod_cast h
  have K : 3*(n:ℝ)*v ≤ (3*(m:ℝ)-1)*v :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact ((window hn hj hv).2.trans_le K).trans (window hm hi hv).1

theorem value_eq_iff (hn : 2 ≤ n) (hj : j ≤ n) (hm : 2 ≤ m)
    (hi : i ≤ m) (hv : 2.06 ≤ v) :
    value n j (2*v) = value m i (2*v) ↔ n = m ∧ j = i := by
  refine ⟨fun H => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  have h : n = m := le_antisymm
    (le_of_not_gt fun h => (size_strict hm hi hn hj hv h).ne H.symm)
    (le_of_not_gt fun h => (size_strict hn hj hm hi hv h).ne H)
  subst m
  exact ⟨rfl,le_antisymm
    (le_of_not_gt fun h => (weight_strict hn hj h _).ne H.symm)
    (le_of_not_gt fun h => (weight_strict hn hi h _).ne H)⟩

end CFMPA.Family
