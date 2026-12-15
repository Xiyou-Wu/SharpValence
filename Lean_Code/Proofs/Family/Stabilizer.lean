import Lean_Code.Proofs.Family.Count
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! R2 §12. Stabilizer orders of weighted words and labelled
combinatorial automorphism counts. -/
noncomputable section
namespace CFMPA.Family
open scoped Classical
variable {n : ℕ} [NeZero n] {j r : ℕ}

def autOrder (w : Weighted n j) := Nat.card (AddAction.stabilizer (ZMod n) w)

theorem autOrder_iso (hn : 2 ≤ n) (w : Weighted n j) :
    Nat.card (Iso w.1 w.1) = autOrder w := by
  let e : {k // Shift w.1 w.1 k} ≃ ↥(AddAction.stabilizer (ZMod n) w) :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro k
      exact ((AddAction.mem_stabilizer_iff).trans (shift_iff w w k)).symm)
  exact Nat.card_congr ((rotationEquiv hn w.1 w.1).trans e)

theorem member_iff (H : AddSubgroup (ZMod n)) (k : ZMod n) :
    k ∈ H ↔ addOrderOf k ∣ Nat.card H := by
  let S := Finset.univ.filter (fun a : ZMod n => a ∈ H)
  let A := Finset.univ.filter (fun a : ZMod n => Nat.card H • a = 0)
  have he : S.card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun a => a ∈ H)).symm
  have E : S = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      have h := addOrderOf_dvd_natCard (⟨a,ha'⟩ : H)
      rw [addOrderOf_dvd_iff_nsmul_eq_zero] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Subtype.val h⟩
    · rw [he]
      exact IsAddCyclic.card_nsmul_eq_zero_le Nat.card_pos
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  simpa only [S,A,Finset.mem_filter,Finset.mem_univ,true_and] using
    (show k ∈ S ↔ k ∈ A from E ▸ Iff.rfl)

theorem autOrder_dvd (w : Weighted n j) : autOrder w ∣ n.gcd j := by
  let H := AddAction.stabilizer (ZMod n) w
  obtain ⟨x,hx⟩ := (isAddCyclic_iff_exists_addOrderOf_eq_natCard (α := H)).mp inferInstance
  have eq : addOrderOf x.1 = autOrder w := (addOrderOf_injective H.subtype
    H.subtype_injective x).trans hx
  rw [← eq,Nat.dvd_gcd_iff]
  refine ⟨by simpa only [ZMod.card] using (addOrderOf_dvd_card (x := x.1)),?_⟩
  exact fixed_dvd x.1 ⟨w,x.property⟩

theorem fixed_by_order (hr : r ∣ n.gcd j) :
    (Finset.univ.filter (fun w : Weighted n j => r ∣ autOrder w)).card =
      (n/r).choose (j/r) := by
  obtain ⟨hn,hj⟩ := Nat.dvd_gcd_iff.mp hr
  have hcard : (Finset.univ.filter (fun a : ZMod n => addOrderOf a = r)).card = r.totient :=
    IsAddCyclic.card_addOrderOf_eq_totient (by rw [ZMod.card]; exact hn)
  have hpos := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hn (NeZero.pos n))
  rw [← hcard] at hpos
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  have ha' := (Finset.mem_filter.mp ha).2
  have K : ∀ w : Weighted n j, w ∈ AddAction.fixedBy (Weighted n j) a ↔ r ∣ autOrder w := by
    intro w
    rw [← ha']
    exact member_iff (AddAction.stabilizer (ZMod n) w) a
  have f := fixed_count a j
  rw [Fintype.card_subtype,ha',if_pos hj] at f
  simpa only [K] using f

end CFMPA.Family
