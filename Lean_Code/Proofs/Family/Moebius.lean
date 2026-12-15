import Lean_Code.Proofs.Family.Stabilizer

/-! R2 §12. Invert the subgroup counts by summing μ over each word's
possible stabilizers. This includes constant words and weight zero. -/
noncomputable section
namespace CFMPA.Family
open scoped Classical ArithmeticFunction.Moebius
variable {n : ℕ} [NeZero n] {j r : ℕ}

theorem mu_indicator {g h r : ℕ} (hg : 0 < g) (hr : r ∣ g) (hh : h ∣ g) :
    (∑ d ∈ (g/r).divisors, if r*d ∣ h then μ d else 0) = if h = r then 1 else 0 := by
  have hp := Nat.pos_of_dvd_of_pos hh hg
  have rp := Nat.pos_of_dvd_of_pos hr hg
  by_cases e : r ∣ h
  · have K : (g/r).divisors.filter (fun d => r*d ∣ h) = (h/r).divisors := by
      ext d
      have gne := (Nat.div_pos (Nat.le_of_dvd hg hr) rp).ne'
      have hne := (Nat.div_pos (Nat.le_of_dvd hp e) rp).ne'
      simp only [Finset.mem_filter,Nat.mem_divisors,gne,hne,ne_eq,not_false_eq_true,
        and_true,Nat.dvd_div_iff_mul_dvd hr,Nat.dvd_div_iff_mul_dvd e]
      exact ⟨And.right,fun a => ⟨a.trans hh,a⟩⟩
    rw [← Finset.sum_filter,K,← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
    have H : h/r = 1 ↔ h = r := by
      constructor
      · intro H
        exact (Nat.mul_div_cancel' e).symm.trans (by rw [H,mul_one])
      · intro H
        rw [H,Nat.div_self rp]
    simp only [H]
  · have none : ∀ d, ¬r*d ∣ h := fun _ h => e (dvd_of_mul_right_dvd h)
    simp [none,show h ≠ r from fun h' => e (h' ▸ dvd_rfl)]

theorem word_refinement (hr : r ∣ n.gcd j) :
    (∑ d ∈ (n.gcd j/r).divisors, μ d * ((n/(r*d)).choose (j/(r*d)):ℤ)) =
    ((Finset.univ.filter (fun w : Weighted n j => autOrder w = r)).card:ℤ) := by
  have H (d : ℕ) (hd : d ∈ (n.gcd j/r).divisors) : r*d ∣ n.gcd j :=
    (Nat.dvd_div_iff_mul_dvd hr).mp (Nat.mem_divisors.mp hd).1
  calc
    _ = ∑ d ∈ (n.gcd j/r).divisors, ∑ w : Weighted n j, if r*d ∣ autOrder w then μ d else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← fixed_by_order (H d hd),← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [Finset.sum_comm,Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [mu_indicator (Nat.gcd_pos_of_pos_left j (NeZero.pos _)) hr (autOrder_dvd w)]
      split <;> simp

def classOrder : Classes n j → ℕ := Quotient.lift autOrder (by
  intro w v h
  exact Nat.card_congr (AddAction.stabilizerEquivStabilizerOfOrbitRel h).toEquiv)

theorem classOrder_eq (w : Weighted n j) : classOrder (classOf w) = autOrder w := rfl

def refinedCount (n : ℕ) [NeZero n] (j r : ℕ) :=
  Nat.card {c : Classes n j // classOrder c = r}

theorem class_fiber (c : Classes n j) :
    (Finset.univ.filter (fun w : Weighted n j => classOf w = c)).card * classOrder c = n := by
  induction c using Quotient.inductionOn with
  | _ w =>
    have H : (Finset.univ.filter (fun v : Weighted n j => classOf v = classOf w)).card =
        Nat.card ↥(AddAction.orbit (ZMod n) w) := by
      letI : Fintype ↥(AddAction.orbit (ZMod n) w) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      congr 1
      exact Finset.filter_congr fun _ _ => Quotient.eq.trans AddAction.orbitRel_apply
    change (Finset.univ.filter (fun v : Weighted n j => classOf v = classOf w)).card *
      autOrder w = _
    rw [H,autOrder,← Nat.card_prod,Nat.card_congr
      (AddAction.orbitProdStabilizerEquivAddGroup (ZMod n) w),Nat.card_eq_fintype_card,ZMod.card]

theorem class_refinement (r : ℕ) :
    (Finset.univ.filter (fun w : Weighted n j => autOrder w = r)).card * r =
      refinedCount n j r * n := by
  letI : Fintype (Classes n j) := Fintype.ofFinite _
  rw [refinedCount,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Finset.card_filter,Finset.card_filter,← Finset.sum_fiberwise _ classOf,
    Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  have K : (∑ w : Weighted n j with classOf w = c, if autOrder w = r then 1 else 0) =
      ∑ _w : Weighted n j with classOf _w = c, if classOrder c = r then 1 else 0 := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← (Finset.mem_filter.mp hw).2,classOrder_eq]
  rw [K,Finset.sum_const,smul_eq_mul]
  split
  next h => rw [mul_one,one_mul,← h,class_fiber]
  next => simp

theorem refined_multiplicity (hr : r ∣ n.gcd j) :
    (refinedCount n j r:ℤ) * n =
    (∑ d ∈ (n.gcd j/r).divisors, μ d * ((n/(r*d)).choose (j/(r*d)):ℤ)) * r := by
  rw [word_refinement hr]
  exact_mod_cast (class_refinement (n := n) (j := j) r).symm

end CFMPA.Family
