import Lean_Code.Proofs.Family.Fibers

/-! R2 Theorem 1.5, lines 139–154 and 2829–2844.
Size and weight are not fixed when forming the isometry quotient. -/
noncomputable section
namespace CFMPA.Family
open CFMPA.Kojima CFMP7 CFMP7.Spec
open scoped Classical ArithmeticFunction.Moebius

def number (v : ℝ) := Nat.card (IsometryTypes v)
def refined (v : ℝ) (r : ℕ) := Nat.card {c : IsometryTypes v // isomOrder c = r}

variable {n : ℕ} [NeZero n] {j r : ℕ} (hn : 2 ≤ n) (hj : j ≤ n)
include hn hj
theorem number_eq : number (V n j) = Nat.card (Classes n j) :=
  Nat.card_congr (classesEquiv hn hj).symm

theorem fiber_multiplicity :
    (number (V n j) : ℝ) = 1/(n:ℝ) *
      ∑ d ∈ (n.gcd j).divisors, (d.totient : ℝ) * (n/d).choose (j/d) := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [number_eq hn hj,one_div,← div_eq_inv_mul,eq_div_iff hp]
  exact_mod_cast burnside (n := n) j

theorem fiber_lower : ⌈1/(n:ℝ) * n.choose j⌉₊ ≤ number (V n j) := by
  rw [number_eq hn hj,Nat.ceil_le,one_div,← div_eq_inv_mul,
    div_le_iff₀ (by exact_mod_cast NeZero.pos n : 0 < (n:ℝ))]
  exact_mod_cast lower_bound (n := n) j

omit hj in
theorem fiber_central : (2:ℝ)^n / (n*(n+1:ℝ)) ≤ number (V n (n/2)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [number_eq hn (Nat.div_le_self _ 2),div_le_iff₀ (by positivity),← mul_assoc]
  exact_mod_cast central_bound (n := n)

theorem refined_eq (r : ℕ) : refined (V n j) r = refinedCount n j r := by
  symm
  exact Nat.card_congr (Equiv.subtypeEquiv (classesEquiv hn hj)
    (fun c => by rw [isomOrder_eq]))

theorem fiber_refined (hr : r ∣ n.gcd j) :
    (refined (V n j) r : ℝ) = (r:ℝ)/n *
      ∑ d ∈ (n.gcd j/r).divisors, (μ d : ℤ) * ((n/(r*d)).choose (j/(r*d)):ℝ) := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [refined_eq hn hj,div_mul_eq_mul_div,eq_div_iff hp,mul_comm (r:ℝ)]
  exact_mod_cast refined_multiplicity hr

omit hj in
theorem fiber_odd (h : n = 2*j+1) :
    number (V n j) = n.choose j / n ∧ ∀ c : IsometryTypes (V n j), isomOrder c = 1 := by
  have hj : j ≤ n := by omega
  obtain ⟨eq,hg⟩ := odd_case h
  refine ⟨(number_eq hn hj).trans eq,fun c => ?_⟩
  obtain ⟨x,rfl⟩ := (classesEquiv hn hj).surjective c
  rw [isomOrder_eq]
  induction x using Quotient.inductionOn with
  | _ w => exact hg w

omit hn hj in
theorem fiber_six (M : WordSpace AABABB) (N : WordSpace AABBAB) :
    physical (pairing AABABB) M.L = V 6 3 ∧ physical (pairing AABBAB) N.L = V 6 3 ∧
      ¬ Nonempty (M.Space ≃ᵢ N.Space) := by
  rw [family_volume _ M.geo,family_volume _ N.geo,same_weight.1,same_weight.2,
    M.isometry_iff N (by decide),← iso_iff_shift (by decide : 2 ≤ 6)]
  exact ⟨rfl,rfl,different⟩

end CFMPA.Family
#print axioms CFMPA.Family.fiber_refined
