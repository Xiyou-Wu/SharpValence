import Lean_Code.Proofs.Quant.CycleCharge

noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open scoped Classical
open Finset Style
variable {D : Size}



def classes (D : Size) (n : ℕ) : Setoid (p D n).Ticket where
  r x y := (p D (n+1)).same x y
  iseqv := ⟨(p D (n+1)).refl, (stable D (n+1)).symm, (stable D (n+1)).trans⟩

def Position (D : Size) (n : ℕ) := Quotient (classes D n)
def position (D : Size) (n : ℕ) (x : (p D n).Ticket) : Position D n := Quotient.mk _ x

theorem position_surjective (n) : Function.Surjective (position D n) := by
  intro c
  exact Quotient.exists_rep c

instance positionFinite (n) : Fintype (Position D n) :=
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  Fintype.ofSurjective _ (position_surjective n)

theorem position_eq (n) (x y : (p D n).Ticket) :
    position D n x = position D n y ↔ (p D (n+1)).same x y :=
  Quotient.eq

theorem role_eq (n) (x y : (p D n).Ticket) (h : position D n x = position D n y) :
    x.role = y.role := by
  have H := (position_eq n x y).mp h
  change (p D n).equivalent x y at H
  rcases H with ⟨_,he,_⟩|⟨a,b,_⟩
  · exact he
  exact a.trans b.symm

def group (D : Size) (n : ℕ) (f : X D (n+1) → ℝ) (c : Position D n) :=
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  ∑ x : (p D n).Ticket, if x.role = false ∧ position D n x = c then f x else 0

theorem group_nonneg (n) {f : X D (n+1) → ℝ} (h : ∀ x, 0 ≤ f x) (c : Position D n) :
    0 ≤ group D n f c := by
  unfold group
  exact sum_nonneg fun x _ => by split; exact h x; exact le_rfl

theorem group_test (n) (f : X D (n+1) → ℝ) (h : Position D n → ℝ) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    ∑ c, group D n f c * h c =
      ∑ x : (p D n).Ticket, if x.role = false then f x * h (position D n x) else 0 := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  simp only [group,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by cases hx : x.role <;> simp [ite_mul]

theorem group_bilinear (n) (f g : X D (n+1) → ℝ) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    ∑ c, group D n f c * group D n g c =
      ∑ x : (p D n).Ticket, ∑ y : (p D n).Ticket,
        if x.role = false ∧ (p D (n+1)).same x y then f x * g y else 0 := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  rw [group_test]
  refine sum_congr rfl fun x _ => ?_
  cases hx : x.role
  · simp only [if_true,true_and,group,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : position D n x = position D n y
    · simp [←position_eq,h,(role_eq n x y h).symm.trans hx]
    simp [←position_eq,h,Ne.symm h]
  simp



variable {n : ℕ}

theorem ticket_sum (n : ℕ) (f : X D n → Bool → ℕ → ℝ)
    (hz : ∀ i r j, j ≤ (style D n i).last → ¬(style D n i).usable j → f i r j = 0) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    ∑ y : (p D n).Ticket, f y.parent y.role y.slot =
    ∑ i, ∑ r : Bool, ∑ j ∈ range ((style D n i).last+1), f i r j := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  have he (i : X D n) (r : Bool) (j : ℕ) (hj : j ≤ (style D n i).last) :
      f i r j = ∑ y : (p D n).Ticket, if y.parent = i ∧ y.role = r ∧ y.slot = j
        then f y.parent y.role y.slot else 0 := by
    by_cases h : (style D n i).usable j
    · obtain ⟨hl,hm⟩ := aligned D n i
      have ok : ∀ u, j = tip ((p D n).last i) u → ¬(p D n).ban i u := by
        rintro u he ⟨b,hb⟩
        rw [hl] at he
        rw [hm] at hb
        exact h.2 u he b hb
      let z : (p D n).Ticket := ⟨i,r,j,hl.symm ▸ hj,ok⟩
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
    _ = ∑ i, ∑ r : Bool, ∑ j ∈ range ((style D n i).last+1),
        ∑ y : (p D n).Ticket, if y.parent = i ∧ y.role = r ∧ y.slot = j
        then f y.parent y.role y.slot else 0 := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun r _ =>
        sum_congr rfl fun j hj => he i r j (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = _ := by
      simp only [show ∀ i r, (∑ j ∈ range ((style D n i).last+1), ∑ y : (p D n).Ticket,
        if y.parent = i ∧ y.role = r ∧ y.slot = j then f y.parent y.role y.slot else 0) =
        ∑ y : (p D n).Ticket, ∑ j ∈ range ((style D n i).last+1),
        if y.parent = i ∧ y.role = r ∧ y.slot = j then f y.parent y.role y.slot else 0 from
          fun i r => sum_comm]
      conv_lhs => arg 2; ext; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have hl := (usable y).1
      simp [ite_and,hl]

theorem unusedC {a : Style} {i} (h : i ≤ a.last) (hn : ¬ a.usable i) : a.rate i = 0 := by
  unfold Style.usable at hn
  push Not at hn
  obtain ⟨u,he,b,hm⟩ := hn h
  rw [he]
  exact zero_on_mark hm

theorem weighted_sum (n : ℕ) (f : X D n → Bool → ℕ → ℝ) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    ∑ y : (p D n).Ticket, share D n y * f y.parent y.role y.slot =
    ∑ i, ∑ r : Bool, ∑ j ∈ range ((style D n i).last+1), (style D n i).rate j * f i r j :=
  ticket_sum n (fun i r j => (style D n i).rate j * f i r j)
    (fun _ _ _ h hn => by dsimp; rw [unusedC h hn,zero_mul])

def E (D : Size) (n) (f g : X D n → ℝ) :=
  ∑ x, ∑ y, f x * g y * coeff D n x y

def amount (D : Size) (n) (f g : X D (n+1) → ℝ) := ∑ c, group D n f c * group D n g c

theorem energy_group (n) (f g : X D (n+1) → ℝ) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    E D (n+1) f g + amount D n f g =
      ∑ x : (p D n).Ticket, ∑ y : (p D n).Ticket, f x * g y * due D n x y := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  rw [amount,group_bilinear]
  simp only [due,mul_add,sum_add_distrib,E,mul_ite,mul_one,mul_zero]
  rfl

theorem E_nonneg (n) {f g : X D n → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ E D n f g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hf _) (hg _))
    (coeff_nonneg _ _ _)


end CFMPA.Quant.Physical.Cycle
