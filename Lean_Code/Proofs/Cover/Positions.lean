import Lean_Code.Proofs.Quant.Stable
import Lean_Code.Proofs.Cover.CenterFlow

/-! R2 ch:products. Keep zero positions in the quotient. A leaf
position has zero throughput, even when it carries positive edge mass. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Finset
open scoped Classical

def classes (n : ℕ) : Setoid (p n).Ticket where
  r x y := (p (n+1)).same x y
  iseqv := ⟨(p (n+1)).refl, (stable (n+1)).symm, (stable (n+1)).trans⟩

def Position (n : ℕ) := Quotient (classes n)
def position (n : ℕ) (x : (p n).Ticket) : Position n := Quotient.mk _ x

theorem position_surjective (n) : Function.Surjective (position n) := by
  intro c
  exact Quotient.exists_rep c

instance positionFinite (n) : Fintype (Position n) :=
  letI : Fintype (p n).Ticket := finiteX (n+1)
  Fintype.ofSurjective _ (position_surjective n)

theorem position_eq (n) (x y : (p n).Ticket) :
    position n x = position n y ↔ (p (n+1)).same x y :=
  Quotient.eq

theorem role_eq (n) (x y : (p n).Ticket) (h : position n x = position n y) :
    x.role = y.role := by
  have H := (position_eq n x y).mp h
  change (p n).equivalent x y at H
  rcases H with ⟨_,he,_⟩|⟨a,b,_⟩
  · exact he
  exact a.trans b.symm

def group (n : ℕ) (f : X (n+1) → ℝ) (c : Position n) :=
  letI : Fintype (p n).Ticket := finiteX (n+1)
  ∑ x : (p n).Ticket, if x.role = false ∧ position n x = c then f x else 0

theorem group_nonneg (n) {f : X (n+1) → ℝ} (h : ∀ x, 0 ≤ f x) (c : Position n) :
    0 ≤ group n f c := by
  unfold group
  exact sum_nonneg fun x _ => by split; exact h x; exact le_rfl

theorem group_test (n) (f : X (n+1) → ℝ) (h : Position n → ℝ) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    ∑ c, group n f c * h c =
      ∑ x : (p n).Ticket, if x.role = false then f x * h (position n x) else 0 := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  simp only [group,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by cases hx : x.role <;> simp [ite_mul]

theorem group_bilinear (n) (f g : X (n+1) → ℝ) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    ∑ c, group n f c * group n g c =
      ∑ x : (p n).Ticket, ∑ y : (p n).Ticket,
        if x.role = false ∧ (p (n+1)).same x y then f x * g y else 0 := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  rw [group_test]
  refine sum_congr rfl fun x _ => ?_
  cases hx : x.role
  · simp only [if_true,true_and,group,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : position n x = position n y
    · simp [←position_eq,h,(role_eq n x y h).symm.trans hx]
    simp [←position_eq,h,Ne.symm h]
  simp

end CFMPA.Quant.Physical
