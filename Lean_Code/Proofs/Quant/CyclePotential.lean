import Lean_Code.Proofs.Quant.CycleSum

noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open scoped Classical
open Finset Style
variable {D : Size}

theorem cost_charge (x y : X D n) :
    cost (style D n x) (style D n y) (charge D n x y) =
      (if (p D n).same x y then cost (style D n x) (style D n x) (onRow (style D n x)) else 0) +
      ∑ u, if (p D n).near x y u then cost (style D n x) (style D n y)
        (across (style D n x) (style D n y) u) else 0 := by
  unfold charge
  simp only [Fintype.sum_bool,cost_add,cost_if]
  by_cases he : (p D n).same x y
  · rw [(labeled D n).equal he]
  simp [he]

theorem cost_decrease (x y : X D n) :
    cost (style D n x) (style D n y) (charge D n x y) ≤ coeff D n x y := by
  rw [cost_charge,coeff]
  apply add_le_add
  · split
    · exact Style.diag_bound _ (ordinary x)
    exact le_rfl
  apply sum_le_sum
  intro u _
  split
  next h => exact Style.cross_bound _ _ _ (compatible h)
  exact le_rfl

def bound (D : Size) (n) (f g : X D n → ℝ) :=
  ∑ x, ∑ y, f x * g y * cost (style D n x) (style D n y) (charge D n x y)

theorem bound_sum (n) (f g : X D n → ℝ) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    bound D n f g =
    ∑ x : (p D n).Ticket, ∑ y : (p D n).Ticket,
      (f x.parent * share D n x) * (g y.parent * share D n y) *
      charge D n x.parent y.parent x.role y.role x.slot y.slot := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  let F (i j : X D n) (r s : Bool) (a b : ℕ) :=
    (f i * (style D n i).rate a) * (g j * (style D n j).rate b) * charge D n i j r s a b
  let H (i : X D n) (r : Bool) (a : ℕ) :=
    ∑ y : (p D n).Ticket, F i y.parent r y.role a y.slot
  have hh (i r j) (h : j ≤ (style D n i).last) (hu : ¬(style D n i).usable j) :
      H i r j = 0 := by simp [H,F,unused h hu]
  change bound D n f g = ∑ y : (p D n).Ticket, H y.parent y.role y.slot
  unfold bound
  rw [ticket_sum n H hh]
  refine sum_congr rfl fun i _ => ?_
  unfold H
  have hs (r a) : (∑ y : (p D n).Ticket, F i y.parent r y.role a y.slot) =
      ∑ j, ∑ s : Bool, ∑ b ∈ range ((style D n j).last+1), F i j r s a b :=
    ticket_sum n (fun j s b => F i j r s a b) (fun _ _ _ h hu => by simp [F,unused h hu])
  simp only [hs]
  conv_rhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm (s := (univ : Finset Bool))]
  refine sum_congr rfl fun j _ => ?_
  simp only [cost,mul_sum]
  exact sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun b _ => by unfold F; ring

theorem first_estimate {f g : X D n → ℝ} {a b : X D (n+1) → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : ∀ i : (p D n).Ticket, a i = f i.parent * share D n i)
    (hb : ∀ i : (p D n).Ticket, b i = g i.parent * share D n i) :
    E D (n+1) a b + amount D n a b ≤ bound D n f g := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  rw [energy_group,bound_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [ha,hb]
  exact mul_le_mul_of_nonneg_left (due_le_charge _ _)
    (mul_nonneg (mul_nonneg (hf _) (share_nonneg D _ _)) (mul_nonneg (hg _) (share_nonneg D _ _)))

theorem physical_step {f g : X D n → ℝ} {a b : X D (n+1) → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : ∀ i : (p D n).Ticket, a i = f i.parent * share D n i)
    (hb : ∀ i : (p D n).Ticket, b i = g i.parent * share D n i) :
    E D (n+1) a b + amount D n a b ≤ E D n f g := by
  apply le_trans (first_estimate hf hg ha hb)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (cost_decrease _ _) (mul_nonneg (hf _) (hg _))


end CFMPA.Quant.Physical.Cycle
