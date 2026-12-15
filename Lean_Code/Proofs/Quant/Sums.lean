import Lean_Code.Proofs.Quant.Allocation
import Lean_Code.Proofs.Cover.Positions
import Lean_Code.Proofs.Hessian.Initial

/-! Pairwise summation on the actual tickets, including the omitted
endpoint conventions. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Style Finset
open scoped Classical

variable {n : ℕ}

theorem ticket_sum (n : ℕ) (f : X n → Bool → ℕ → ℝ)
    (hz : ∀ i r j, j ≤ (style n i).last → ¬(style n i).usable j → f i r j = 0) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    ∑ y : (p n).Ticket, f y.parent y.role y.slot =
    ∑ i, ∑ r : Bool, ∑ j ∈ range ((style n i).last+1), f i r j := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  have he (i : X n) (r : Bool) (j : ℕ) (hj : j ≤ (style n i).last) :
      f i r j = ∑ y : (p n).Ticket, if y.parent = i ∧ y.role = r ∧ y.slot = j
        then f y.parent y.role y.slot else 0 := by
    by_cases h : (style n i).usable j
    · obtain ⟨hl,hm⟩ := aligned n i
      have ok : ∀ u, j = tip ((p n).last i) u → ¬(p n).ban i u := by
        rintro u he ⟨b,hb⟩
        rw [hl] at he
        rw [hm] at hb
        exact h.2 u he b hb
      let z : (p n).Ticket := ⟨i,r,j,hl.symm ▸ hj,ok⟩
      rw [sum_eq_single z]
      · simp [z]
      · rintro ⟨x,b,k,hk,hb⟩ _ hn
        split
        next hs =>
          dsimp at hs
          obtain ⟨rfl,rfl,rfl⟩ := hs
          exact (hn rfl).elim
        rfl
      · simp
    rw [hz i r j hj h]
    symm
    apply sum_eq_zero
    intro y _
    split
    next h' =>
      obtain ⟨rfl,rfl,rfl⟩ := h'
      exact (h (usable y)).elim
    rfl
  symm
  calc
    _ = ∑ i, ∑ r : Bool, ∑ j ∈ range ((style n i).last+1),
        ∑ y : (p n).Ticket, if y.parent = i ∧ y.role = r ∧ y.slot = j
        then f y.parent y.role y.slot else 0 := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun r _ =>
        sum_congr rfl fun j hj => he i r j (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = _ := by
      simp only [show ∀ i r, (∑ j ∈ range ((style n i).last+1), ∑ y : (p n).Ticket,
        if y.parent = i ∧ y.role = r ∧ y.slot = j then f y.parent y.role y.slot else 0) =
        ∑ y : (p n).Ticket, ∑ j ∈ range ((style n i).last+1),
        if y.parent = i ∧ y.role = r ∧ y.slot = j then f y.parent y.role y.slot else 0 from
          fun i r => sum_comm]
      conv_lhs => arg 2; ext; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have hl := (usable y).1
      simp [ite_and,hl]

theorem unused {a : Style} {i} (h : i ≤ a.last) (hn : ¬ a.usable i) : a.rate i = 0 := by
  unfold Style.usable at hn
  push Not at hn
  obtain ⟨u,he,b,hm⟩ := hn h
  rw [he]
  exact zero_on_mark hm

theorem weighted_sum (n : ℕ) (f : X n → Bool → ℕ → ℝ) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    ∑ y : (p n).Ticket, share n y * f y.parent y.role y.slot =
    ∑ i, ∑ r : Bool, ∑ j ∈ range ((style n i).last+1), (style n i).rate j * f i r j :=
  ticket_sum n (fun i r j => (style n i).rate j * f i r j)
    (fun _ _ _ h hn => by dsimp; rw [unused h hn,zero_mul])

def E (n) (f g : X n → ℝ) :=
  ∑ x, ∑ y, f x * g y * coeff n x y

def amount (n) (f g : X (n+1) → ℝ) := ∑ c, group n f c * group n g c

theorem energy_group (n) (f g : X (n+1) → ℝ) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    E (n+1) f g + amount n f g =
      ∑ x : (p n).Ticket, ∑ y : (p n).Ticket, f x * g y * due n x y := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  rw [amount,group_bilinear]
  simp only [due,mul_add,sum_add_distrib,E,mul_ite,mul_one,mul_zero]
  rfl

theorem E_nonneg (n) {f g : X n → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ E n f g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hf _) (hg _))
    (coeff_nonneg _ _ _)

end CFMPA.Quant.Physical
