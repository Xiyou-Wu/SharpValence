import Lean_Code.Proofs.Family.Moebius

/-! R2 end of §12. Trivial combinatorial stabilizers at coprime
weight, and the two words of length six. -/
namespace CFMPA.Family
open scoped Classical
variable {n : ℕ} [NeZero n] {j : ℕ}

theorem coprime_order (h : n.Coprime j) (w : Weighted n j) : autOrder w = 1 :=
  Nat.eq_one_of_dvd_one (h ▸ autOrder_dvd w : autOrder w ∣ 1)

theorem coprime_count (h : n.Coprime j) : Nat.card (Classes n j) = n.choose j / n := by
  rw [multiplicity,h.gcd_eq_one]
  simp

theorem odd_case (hn : n = 2*j+1) :
    Nat.card (Classes n j) = n.choose j / n ∧
    ∀ w : Weighted n j, autOrder w = 1 := by
  have H : n.Coprime j := by
    have H₁ := Nat.gcd_dvd_left n j
    have H₂ := Nat.gcd_dvd_right n j
    have h : n.gcd j ∣ 1 := by
      rw [hn] at H₁
      rw [hn] at H₂ ⊢
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right H₂ 2)).mp H₁
    exact Nat.eq_one_of_dvd_one h
  exact ⟨coprime_count H,coprime_order H⟩

def AABABB : Word 6 := fun i => ![false,false,true,false,true,true] i
def AABBAB : Word 6 := fun i => ![false,false,true,true,false,true] i

theorem same_weight : weight AABABB = 3 ∧ weight AABBAB = 3 := by decide +kernel

theorem reversed : ∀ i, AABBAB (1-i) = AABABB i := by decide +kernel

theorem different : ¬ Nonempty (Iso AABABB AABBAB) := by
  rw [iso_iff_shift (by decide : 2 ≤ 6)]
  unfold Shift
  decide +kernel

end CFMPA.Family
