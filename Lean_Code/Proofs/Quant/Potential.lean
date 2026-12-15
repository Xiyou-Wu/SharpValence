import Lean_Code.Proofs.Quant.Sums

/-! R2 Lemma 5.3, the physical form of the energy inequality. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Style Finset
open scoped Classical

variable {n : ℕ}

theorem cost_add (a b : Style) (f g : Bool → Bool → ℕ → ℕ → ℝ) :
    cost a b (fun r s i j => f r s i j + g r s i j) = cost a b f + cost a b g := by
  simp only [cost,mul_add,sum_add_distrib]

theorem cost_if (a b : Style) (P : Prop) [Decidable P] (f : Bool → Bool → ℕ → ℕ → ℝ) :
    cost a b (fun r s i j => if P then f r s i j else 0) = if P then cost a b f else 0 := by
  by_cases h : P <;> simp [cost,h]

theorem cost_charge (x y : X n) :
    cost (style n x) (style n y) (charge n x y) =
      (if (p n).same x y then cost (style n x) (style n x) (onRow (style n x)) else 0) +
      ∑ u, if (p n).near x y u then cost (style n x) (style n y)
        (across (style n x) (style n y) u) else 0 := by
  unfold charge
  simp only [Fintype.sum_bool,cost_add,cost_if]
  by_cases he : (p n).same x y
  · rw [(labeled n).equal he]
  simp [he]

theorem cost_decrease (hn : 0 < n) (x y : X n) :
    cost (style n x) (style n y) (charge n x y) ≤ coeff n x y := by
  rw [cost_charge,coeff]
  apply add_le_add
  · split
    · exact Style.diag_bound _ (ordinary hn x)
    exact le_rfl
  apply sum_le_sum
  intro u _
  split
  next h => exact Style.cross_bound _ _ _ (compatible hn h)
  exact le_rfl

def bound (n) (f g : X n → ℝ) :=
  ∑ x, ∑ y, f x * g y * cost (style n x) (style n y) (charge n x y)

theorem bound_sum (n) (f g : X n → ℝ) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    bound n f g =
    ∑ x : (p n).Ticket, ∑ y : (p n).Ticket,
      (f x.parent * share n x) * (g y.parent * share n y) *
      charge n x.parent y.parent x.role y.role x.slot y.slot := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  let F (i j : X n) (r s : Bool) (a b : ℕ) :=
    (f i * (style n i).rate a) * (g j * (style n j).rate b) * charge n i j r s a b
  let H (i : X n) (r : Bool) (a : ℕ) :=
    ∑ y : (p n).Ticket, F i y.parent r y.role a y.slot
  have hh (i r j) (h : j ≤ (style n i).last) (hu : ¬(style n i).usable j) :
      H i r j = 0 := by simp [H,F,unused h hu]
  change bound n f g = ∑ y : (p n).Ticket, H y.parent y.role y.slot
  unfold bound
  rw [ticket_sum n H hh]
  refine sum_congr rfl fun i _ => ?_
  unfold H
  have hs (r a) : (∑ y : (p n).Ticket, F i y.parent r y.role a y.slot) =
      ∑ j, ∑ s : Bool, ∑ b ∈ range ((style n j).last+1), F i j r s a b :=
    ticket_sum n (fun j s b => F i j r s a b) (fun _ _ _ h hu => by simp [F,unused h hu])
  simp only [hs]
  conv_rhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm (s := (univ : Finset Bool))]
  refine sum_congr rfl fun j _ => ?_
  simp only [cost,mul_sum]
  exact sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun b _ => by unfold F; ring

theorem first_estimate {f g : X n → ℝ} {a b : X (n+1) → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : ∀ i : (p n).Ticket, a i = f i.parent * share n i)
    (hb : ∀ i : (p n).Ticket, b i = g i.parent * share n i) :
    E (n+1) a b + amount n a b ≤ bound n f g := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  rw [energy_group,bound_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [ha,hb]
  exact mul_le_mul_of_nonneg_left (due_le_charge _ _)
    (mul_nonneg (mul_nonneg (hf _) (share_nonneg _ _)) (mul_nonneg (hg _) (share_nonneg _ _)))

theorem physical_step (hn : 0 < n) {f g : X n → ℝ} {a b : X (n+1) → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : ∀ i : (p n).Ticket, a i = f i.parent * share n i)
    (hb : ∀ i : (p n).Ticket, b i = g i.parent * share n i) :
    E (n+1) a b + amount n a b ≤ E n f g := by
  apply le_trans (first_estimate hf hg ha hb)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (cost_decrease hn _ _) (mul_nonneg (hf _) (hg _))

end CFMPA.Quant.Physical
