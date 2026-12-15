import Lean_Code.Proofs.Family.Fixed
import Mathlib.Data.Nat.Choose.Sum

/-! R2 §12. Burnside count of the actual combinatorial isomorphism
classes at fixed weight, prior to the geometric rigidity step. -/
noncomputable section
namespace CFMPA.Family
open scoped Classical
variable {n : ℕ} [NeZero n]

abbrev Classes (n : ℕ) [NeZero n] (j : ℕ) :=
  Quotient (AddAction.orbitRel (ZMod n) (Weighted n j))

def classOf {j : ℕ} (w : Weighted n j) : Classes n j := Quotient.mk _ w

theorem class_eq_iff {j : ℕ} (hn : 2 ≤ n) (w v : Weighted n j) :
    classOf w = classOf v ↔ Nonempty (Iso w.1 v.1) :=
  Quotient.eq.trans (orbit_iff hn w v)

theorem order_sum (f : ℕ → ℕ) :
    (∑ k : ZMod n, f (addOrderOf k)) = ∑ d ∈ n.divisors, d.totient * f d := by
  have H : ∀ i ∈ (Finset.univ : Finset (ZMod n)), addOrderOf i ∈ n.divisors := by
    intro i _
    exact Nat.mem_divisors.mpr ⟨by simpa only [ZMod.card] using (addOrderOf_dvd_card (x := i)),NeZero.ne _⟩
  rw [← Finset.sum_fiberwise_of_maps_to H]
  apply Finset.sum_congr rfl
  intro d hd
  have D : d ∣ Fintype.card (ZMod n) := by rw [ZMod.card]; exact (Nat.mem_divisors.mp hd).1
  calc
    _ = ∑ _k ∈ Finset.univ.filter (fun k : ZMod n => addOrderOf k = d), f d :=
      Finset.sum_congr rfl fun _ h => congrArg f (Finset.mem_filter.mp h).2
    _ = _ := by rw [Finset.sum_const,IsAddCyclic.card_addOrderOf_eq_totient D,smul_eq_mul]

theorem burnside (j : ℕ) :
    Nat.card (Classes n j) * n =
      ∑ d ∈ (n.gcd j).divisors, d.totient * (n/d).choose (j/d) := by
  letI : Fintype (Classes n j) := Fintype.ofFinite _
  letI : ∀ k : ZMod n, Fintype (Fixed k j) := fun _ => Fintype.ofFinite _
  have B := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod n) (Weighted n j)
  rw [ZMod.card] at B
  rw [Nat.card_eq_fintype_card,← B]
  change (∑ k : ZMod n, Fintype.card (Fixed k j)) = _
  simp only [fixed_count]
  rw [order_sum (n := n) (fun d => if d ∣ j then (n/d).choose (j/d) else 0)]
  have he : (n.gcd j).divisors = n.divisors.filter (fun d => d ∣ j) := by
    ext d
    have H := (Nat.gcd_pos_of_pos_left j (NeZero.pos n)).ne'
    simp [Nat.mem_divisors,H,Nat.dvd_gcd_iff,NeZero.ne n]
  rw [he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split <;> simp

theorem multiplicity (j : ℕ) :
    Nat.card (Classes n j) =
      (∑ d ∈ (n.gcd j).divisors, d.totient * (n/d).choose (j/d)) / n :=
  Nat.eq_div_of_mul_eq_right (NeZero.ne _) ((Nat.mul_comm _ _).trans (burnside j))

theorem lower_bound (j : ℕ) : n.choose j ≤ Nat.card (Classes n j) * n := by
  rw [burnside]
  have h : 1 ∈ (n.gcd j).divisors := Nat.mem_divisors.mpr
    ⟨one_dvd _,(Nat.gcd_pos_of_pos_left j (NeZero.pos n)).ne'⟩
  simpa using Finset.single_le_sum (f := fun d : ℕ => d.totient * (n/d).choose (j/d))
    (fun _ _ => Nat.zero_le _) h

theorem central_bound : 2^n ≤ Nat.card (Classes n (n/2)) * n * (n+1) := by
  calc
    2^n = ∑ i ∈ Finset.range (n+1), n.choose i := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _i ∈ Finset.range (n+1), n.choose (n/2) :=
      Finset.sum_le_sum (fun i _ => Nat.choose_le_middle i n)
    _ = n.choose (n/2) * (n+1) := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (lower_bound _)

end CFMPA.Family
