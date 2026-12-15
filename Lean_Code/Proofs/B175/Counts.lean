import Lean_Code.Proofs.B175.Edges

/-! The 147 labels classify quotient edges, including repeated slots on F. -/
noncomputable section
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec

private theorem single : ∀ q : Label, copiesNat q.val = 1 := by decide +kernel

theorem edge_bijective : Function.Bijective weightId := by
  constructor
  · have zero (e : Spec.Edge P) : (edgeTag e).2 = 0 := by
      have h := tag_valid e
      unfold validTag at h
      rw [single] at h
      omega
    exact fun e f h => tag_injective (Prod.ext h ((zero e).trans (zero f).symm))
  · intro q
    have h : validTag (q,0) := by change 0 < copiesNat q.val; rw [single]; decide
    have k : 0 < deg q := lt_of_lt_of_le (by decide) (deg_info q).1
    exact ⟨read P (select (q,0) 0),congrArg Prod.fst (right_ok checkRight_ok (q,0) h 0 k).1⟩

theorem edge_count : Nat.card (Spec.Edge P) = 147 := by
  rw [Nat.card_congr (Equiv.ofBijective weightId edge_bijective), Nat.card_fin]

theorem valences (e : Spec.Edge P) :
    degree P e = if (weightId e).val < 144 then 6 else if (weightId e).val = 144 then 20 else 83 := by
  rw [degree_eq]
  have h : ∀ q : Label, deg q = if q.val < 144 then 6 else if q.val = 144 then 20 else 83 := by
    decide +kernel
  exact h _

end CFMPA.B175
