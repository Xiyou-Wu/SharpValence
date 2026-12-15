import Lean_Code.Proofs.Family.Window
import Lean_Code.Proofs.Family.Automorphism
import Lean_Code.Proofs.Family.Examples
import Lean_Code.Proofs.Family.Link
import Lean_Code.Proofs.Family.Two
import Lean_Code.Proofs.Hessian.OctBound
import Lean_Code.Proofs.Hessian.Spacing

/-! R2 Theorem 1.5. Normalize using the integral for the ideal
octahedron. The transfer to physical volume is isolated below. -/
noncomputable section
namespace CFMPA.Family
open CFMPA.Global CFMPA.Change CFMPA.Oct CFMP7 CFMP7.Spec Real Finset

def V (n j : ℕ) := value n j (2*v8)
variable {n : ℕ} [NeZero n] {j : ℕ}

theorem V_window (hn : 2 ≤ n) (hj : j ≤ n) :
    (3*(n:ℝ)-1)*v8 < V n j ∧ V n j < 3*(n:ℝ)*v8 :=
  window hn hj v8_bound.le

theorem V_minimal (hn : 2 ≤ n) (hj : j ≤ n) {c : ℕ} (hc : c ≤ 3*n)
    (hV : V n j ≤ c*v8) : c = 3*n :=
  minimal hn hj v8_bound.le hc hV

theorem V_eq_iff {m i : ℕ} [NeZero m] (hn : 2 ≤ n) (hj : j ≤ n)
    (hm : 2 ≤ m) (hi : i ≤ m) : V n j = V m i ↔ n = m ∧ j = i :=
  value_eq_iff hn hj hm hi v8_bound.le

theorem V_spacing (hn : 2 ≤ n) (hj : j < n) :
    0 < V n (j+1) - V n j ∧
      (j+2 ≤ n → V n (j+2) - V n (j+1) < V n (j+1) - V n j) :=
  ⟨difference_positive hn hj _,fun h => difference_decreases hn h _⟩

theorem V_asymptotic :
    ∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ {N : ℕ} [NeZero N], 2 ≤ N → M ≤ (N:ℝ) →
      (∀ j : ℕ, j < N → |V N (j+1) - V N j -
        2*π^4 / (N:ℝ)^4 * (1/25-1/169)^2| ≤ K / (N:ℝ)^6) ∧
      |V N N - V N 0 - 2*π^4 / (N:ℝ)^3 * (1/25-1/169)^2| ≤ K / (N:ℝ)^5 := by
  obtain ⟨M,K,hM,hK,H⟩ := difference_asymptotic
  refine ⟨M,K,hM,hK,?_⟩
  intro N _ hn hm
  let c := 2*π^4 / (N:ℝ)^4 * (1/25-1/169)^2
  have B (j : ℕ) (hj : j < N) : |V N (j+1) - V N j - c| ≤ K / (N:ℝ)^6 :=
    H hn hm j hj _
  refine ⟨B,?_⟩
  have e := (abs_sum_le_sum_abs (fun j => V N (j+1) - V N j - c) (range N)).trans
    (sum_le_sum (fun j hj => B j (mem_range.mp hj)))
  rw [sum_sub_distrib,sum_range_sub (V N) N,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at e
  have p : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [show (N:ℝ)*c = 2*π^4 / (N:ℝ)^3 * (1/25-1/169)^2 by unfold c; field_simp,
      show (N:ℝ)*(K / (N:ℝ)^6) = K / (N:ℝ)^5 by field_simp] at e
  exact e

variable (w : Word n) {L : Edge (pairing w) → ℝ}
theorem weight_le : weight w ≤ n := by
  unfold weight
  simpa only [card_univ,ZMod.card] using
    (card_filter_le (univ : Finset (ZMod n)) (fun i => w i = true))

theorem V_dual (g : Equations (pairing w) L) :
    V n (weight w) = ∑ t, dualValue v8 (pull (pairing w) L t) := by
  letI : Fintype (Edge (pairing w)) := Fintype.ofEquiv Bool (twoEdges w).symm
  rw [V,actual w _ g,energy_dual _ _ g]
  ring

theorem V_blocks (g : Geometry (pairing w) L)
    (hd : ∀ x ∈ Hessian.domain, HasFDerivAt Density.blockVolume (schlafli x) x) :
    V n (weight w) = ∑ t, Density.blockVolume (pull (pairing w) L t) := by
  letI : Fintype (Edge (pairing w)) := Fintype.ofEquiv Bool (twoEdges w).symm
  rw [V,actual w _ (geometry_equations _ g),energy_normalized _ _ _ hd regular_limit g]
  ring

end CFMPA.Family
