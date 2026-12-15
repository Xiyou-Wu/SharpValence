import Lean_Code.Proofs.Family.Rotation
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Powerset

/-! R2 §12. Fixed-weight words under the cyclic shift action. -/
noncomputable section
namespace CFMPA.Family
open scoped Classical
variable {n : ℕ} [NeZero n] {j : ℕ}

def support {α : Type} [Fintype α] (w : α → Bool) := Finset.univ.filter (fun i => w i = true)

abbrev Weighted (n : ℕ) [NeZero n] (j : ℕ) := {w : Word n // weight w = j}

theorem shift_weight (w : Word n) (k : ZMod n) :
    weight (n := n) (fun i => w (i+k)) = weight w := by
  unfold weight
  rw [Finset.card_filter,Finset.card_filter]
  exact Equiv.sum_comp (Equiv.addRight k) (fun i => if w i then (1:ℕ) else 0)

instance actionWeighted : AddAction (ZMod n) (Weighted n j) where
  vadd k w := ⟨fun i => w.1 (i+k),(shift_weight w.1 k).trans w.2⟩
  zero_vadd w := by apply Subtype.ext; funext i; exact congrArg w.1 (add_zero _)
  add_vadd a b w := by
    apply Subtype.ext
    funext i
    exact congrArg w.1 (add_assoc i a b).symm

theorem shift_iff (w v : Weighted n j) (k : ZMod n) :
    k +ᵥ v = w ↔ Shift w.1 v.1 k := by
  constructor
  · intro h i
    exact congrFun (congrArg Subtype.val h) i
  · intro h
    exact Subtype.ext (funext h)

theorem orbit_iff (hn : 2 ≤ n) (w v : Weighted n j) :
    (AddAction.orbitRel (ZMod n) (Weighted n j)) w v ↔ Nonempty (Iso w.1 v.1) := by
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff,iso_iff_shift hn]
  exact exists_congr fun k => shift_iff w v k

abbrev Q (k : ZMod n) := ZMod n ⧸ AddSubgroup.zmultiples k
abbrev Fixed (k : ZMod n) (j : ℕ) := ↥(AddAction.fixedBy (Weighted n j) k)
def quotientMap (k : ZMod n) (x : ZMod n) : Q k := x

theorem weight_from_quotient (k : ZMod n) (u : Q k → Bool) :
    weight (n := n) (u ∘ quotientMap k) = addOrderOf k * (support u).card := by
  let e : ZMod n ≃ Q k × AddSubgroup.zmultiples k :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  rw [weight,support,Finset.card_filter,Finset.card_filter]
  calc
    _ = ∑ x : Q k × AddSubgroup.zmultiples k, if u x.1 then (1:ℕ) else 0 := by
      exact e.sum_comp (fun x => if u x.1 then (1:ℕ) else 0)
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases hi : u i <;> simp [hi,Fintype.card_zmultiples]

theorem fixed_factors (k : ZMod n) (w : Fixed k j) :
    ∃ u : Q k → Bool, u ∘ quotientMap k = w.1.1 := by
  have K : AddSubgroup.zmultiples k ≤ AddAction.stabilizer (ZMod n) w.1 :=
    AddSubgroup.zmultiples_le.mpr w.2
  have H : ∀ a b, quotientMap k a = quotientMap k b → w.1.1 a = w.1.1 b := by
    intro a b h
    have e : (-a+b) +ᵥ w.1 = w.1 := K (QuotientAddGroup.eq.mp h)
    have E := (shift_iff w.1 w.1 _).mp e a
    rw [add_neg_cancel_left] at E
    exact E.symm
  let f := Function.surjInv (show Function.Surjective (quotientMap k) from
    QuotientAddGroup.mk_surjective)
  exact ⟨fun q => w.1.1 (f q),funext fun i => H _ _ (Function.surjInv_eq _ _)⟩

theorem fixed_dvd (k : ZMod n) (w : Fixed k j) : addOrderOf k ∣ j := by
  obtain ⟨u,hu⟩ := fixed_factors k w
  exact ⟨(support u).card, w.1.2.symm.trans ((congrArg weight hu.symm).trans
    (weight_from_quotient k u))⟩

def expand (k : ZMod n) (hd : addOrderOf k ∣ j)
    (s : {s : Finset (Q k) // s.card = j / addOrderOf k}) : Fixed k j := by
  let u := fun q => decide (q ∈ s.1)
  have he : support u = s.1 := by ext q; simp [support,u]
  have hw : weight (n := n) (u ∘ quotientMap k) = j := by
    rw [weight_from_quotient,he,s.2,Nat.mul_div_cancel' hd]
  refine ⟨⟨u ∘ quotientMap k,hw⟩,AddAction.mem_fixedBy.mpr ?_⟩
  apply (shift_iff _ _ k).mpr
  intro i
  exact congrArg u (QuotientAddGroup.eq.mpr (by
    rw [show -(i+k)+i = -k from by abel]
    exact (AddSubgroup.zmultiples k).neg_mem (AddSubgroup.mem_zmultiples k)))

theorem expand_bijective (k : ZMod n) (hd : addOrderOf k ∣ j) :
    Function.Bijective (expand k hd) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    ext q
    obtain ⟨i,rfl⟩ := (show Function.Surjective (quotientMap k) from
      QuotientAddGroup.mk_surjective) q
    have H := congrArg (fun z : Fixed k j => z.1.1 i) hab
    change decide (quotientMap k i ∈ a.val) = decide (quotientMap k i ∈ b.val) at H
    simpa using H
  · intro w
    obtain ⟨u,hu⟩ := fixed_factors k w
    have hcard : (support u).card = j / addOrderOf k := by
      apply Nat.eq_div_of_mul_eq_right (addOrderOf_pos k).ne'
      rw [← weight_from_quotient,hu,w.1.2]
    refine ⟨⟨support u,hcard⟩,Subtype.ext (Subtype.ext ?_)⟩
    rw [← hu]
    funext i
    change decide (quotientMap k i ∈ support u) = u (quotientMap k i)
    simp [support]

theorem card_Q (k : ZMod n) : Fintype.card (Q k) = n / addOrderOf k := by
  apply Nat.eq_div_of_mul_eq_right (addOrderOf_pos k).ne'
  let e : ZMod n ≃ Q k × AddSubgroup.zmultiples k :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  have H := Fintype.card_congr e
  rw [Fintype.card_prod,ZMod.card,Fintype.card_zmultiples] at H
  exact (Nat.mul_comm _ _).trans H.symm

theorem fixed_count (k : ZMod n) (j : ℕ) [Fintype (Fixed k j)] :
    Fintype.card (Fixed k j) =
      if addOrderOf k ∣ j then (n / addOrderOf k).choose (j / addOrderOf k) else 0 := by
  split
  next h =>
    rw [← Fintype.card_congr (Equiv.ofBijective (expand k h) (expand_bijective k h)),
      Fintype.card_finset_len,card_Q]
  next h =>
    letI : IsEmpty (Fixed k j) := ⟨fun w => h (fixed_dvd k w)⟩
    exact Fintype.card_eq_zero

end CFMPA.Family
