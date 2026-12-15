import Lean_Code.Proofs.Family.Side

/-! R2 §11. Dimension count for admissible binary colors.
The unique dependence among the side constraints comes from the
constant vector in the kernel of the transposed system. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMPA.Descent.Germ Finset Module
open scoped Classical
variable {T : Type} [Fintype T] (P : Pairing T)

theorem dual_eq (c : Occ T → F) (f : Rep P → F) :
    (equations P).dualMap (dotProductEquiv F (Occ T) c) f =
      ∑ s : Rep P, (sideSum c s.val - sideSum c (mate P s.val)) * f s := by
  change (∑ s, c s * sideSum (f ∘ reprSide P) s) = _
  rw [side_adjoint,← Equiv.sum_comp (both P),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool]
  change sideSum c s.val * f (reprSide P s.val) +
    sideSum c (mate P s.val) * f (reprSide P (mate P s.val)) = _
  rw [repr_mate,repr_val,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_mul]

theorem dual_iff (c : Occ T → F) :
    Valid P c ↔ dotProductEquiv F (Occ T) c ∈ LinearMap.ker (equations P).dualMap := by
  rw [valid_iff,LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro f
    rw [dual_eq]
    exact sum_eq_zero fun s _ => by rw [h s.val,sub_self,zero_mul]
  · intro h u
    have e (s : Rep P) : sideSum c s.val = sideSum c (mate P s.val) := by
      have H := dual_eq P c (Pi.single s 1)
      rw [h] at H
      simp only [LinearMap.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq',mem_univ,if_true] at H
      exact sub_eq_zero.mp H.symm
    have he := e (reprSide P u)
    unfold reprSide at he
    split at he
    · exact he
    · simpa only [mate_twice] using he.symm

theorem ker_rank [Nonempty T] (conn : Conn P) :
    finrank F (LinearMap.ker (equations P)) = 1 := by
  let f : F →ₗ[F] (Rep P → F) := LinearMap.pi fun _ => LinearMap.id
  have E : LinearMap.range f = LinearMap.ker (equations P) := by
    ext x; rw [ker_iff P conn]; exact exists_congr fun _ => eq_comm
  rw [← E,LinearMap.finrank_range_of_inj,Module.finrank_self]
  intro a b h
  let s := reprSide P (mark (Classical.arbitrary T) 0 1 (by decide))
  exact congrFun h s

theorem valid_card [Nonempty T] (conn : Conn P) :
    Nat.card {c : Occ T → F // Valid P c} = 2^(6 * Fintype.card T + 1) := by
  let e : {c : Occ T → F // Valid P c} ≃ ↥(LinearMap.ker (equations P).dualMap) :=
    Equiv.subtypeEquiv (dotProductEquiv F (Occ T)).toEquiv (dual_iff P)
  have he := (equations P).finrank_range_add_finrank_ker
  have he' := (equations P).dualMap.finrank_range_add_finrank_ker
  rw [ker_rank P conn,Module.finrank_fintype_fun_eq_card,rep_card] at he
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,
    ← (dotProductEquiv F (Occ T)).finrank_eq,Module.finrank_fintype_fun_eq_card,occ_card] at he'
  have H : finrank F (LinearMap.ker (equations P).dualMap) = 6 * Fintype.card T + 1 := by omega
  rw [Nat.card_congr e,Module.natCard_eq_pow_finrank (K := F),H,
    show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]]

end CFMPA.Descent.Link
#print axioms CFMPA.Descent.Link.valid_card
