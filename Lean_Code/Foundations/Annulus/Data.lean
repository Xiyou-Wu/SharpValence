import Lean_Code.Foundations.Annulus.Margin

namespace CFMP7.Annulus
open Real
noncomputable section

def B (d : ℝ) : ℝ := log (cosh (d / 2))
def alpha (d : ℝ) : ℝ := arctan (sinh (d / 2))
def phi (h : ℝ) : ℝ := 8 * B h - 6 * alpha h - h / 4
def psi (t : ℝ) : ℝ :=
  4 * ((1+t/2) * log (1+t/2) + (1-t/2) * log (1-t/2))
def xi (t : ℝ) : ℝ := 4*t*arctan (t/2) - 4*log (1+t^2/4)

/-- The three projection budgets added together, with actual insertions I. -/
def projected {ι : Type*} (I : Finset ι) (d μ : ι → ℝ) (X Y : Fin 5 → ℝ)
    (H a b ε : ℝ) : Prop :=
  5*(3/4)*H + 5*(3/5)*(π-ε-alpha a-alpha b) + (1/8)*(2*H-a-b) ≤
    (3/4)*(∑ j, X j) + 2*(3/5)*(∑ j, alpha (Y j)) + ∑ i ∈ I, μ i * d i

/-- Distinct disks, not occurrences. -/
def packed {ι : Type*} (I : Finset ι) (d : ι → ℝ) (X Y : Fin 5 → ℝ)
    (H a b : ℝ) : Prop :=
  (∑ j, B (X j)) + (∑ j, B (Y j)) + (∑ i ∈ I, B (d i)) ≤ H - B a - B b

theorem obstruction {ι : Type*} {I : Finset ι} {d μ : ι → ℝ} {X Y : Fin 5 → ℝ}
    {H a b ε : ℝ}
    (hcost : ∑ i ∈ I, (μ i)^2 ≤ cost)
    (hp : packed I d X Y H a b) (he : projected I d μ X Y H a b ε)
    (hr : ∀ j, 2*(3/4)*X j - 8*B (X j) ≤ psi (3/4))
    (ht : ∀ j, 4*(3/5)*alpha (Y j) - 8*B (Y j) ≤ xi (3/5))
    (hs : ∀ i ∈ I, 2*(μ i * d i) - 8*B (d i) ≤ 1.003*(μ i)^2) :
    margin ε (phi a) (phi b) (psi (3/4)) (xi (3/5)) ≤ 0 := by
  have r := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hr j)
  have t := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ht j)
  have s := Finset.sum_le_sum hs
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at r t s
  unfold packed at hp
  unfold projected at he
  unfold margin phi
  linarith only [r, t, s, hcost, hp, he]

end
end CFMP7.Annulus
