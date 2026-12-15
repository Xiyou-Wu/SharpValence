import Lean_Code.Proofs.Family.Colors

/-! R2 §11. Each side is represented by one occurrence of an
arbitrary two-coloring of each orbit of the side involution. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMPA.Descent.Germ Finset
open scoped Classical
variable {T : Type} (P : Pairing T)

def chosen (s : Occ T) : Prop :=
  letI := linearOrderOfSTO (@WellOrderingRel (Occ T))
  s < mate P s
abbrev Rep := {s : Occ T // chosen P s}

theorem flip (s : Occ T) : chosen P (mate P s) ↔ ¬ chosen P s := by
  letI := linearOrderOfSTO (@WellOrderingRel (Occ T))
  change mate P s < mate P (mate P s) ↔ ¬ s < mate P s
  rw [mate_twice,not_lt]
  exact ⟨le_of_lt,fun h => h.lt_of_ne (mate_ne P s)⟩

def reprSide (s : Occ T) : Rep P :=
  if h : chosen P s then ⟨s,h⟩ else ⟨mate P s,(flip P s).mpr h⟩

theorem repr_mate (s : Occ T) : reprSide P (mate P s) = reprSide P s := by
  apply Subtype.ext
  unfold reprSide
  split_ifs with h k k
  · exact ((flip P s).mp h k).elim
  · rfl
  · exact mate_twice P s
  · exact (h ((flip P s).mpr k)).elim

theorem repr_val (s : Rep P) : reprSide P s.val = s := by
  unfold reprSide; rw [dif_pos s.property]

def both : Rep P × Bool ≃ Occ T where
  toFun p := if p.2 then p.1.val else mate P p.1.val
  invFun s := (reprSide P s,decide (chosen P s))
  left_inv := by
    rintro ⟨s,(_|_)⟩
    · simp [repr_mate,repr_val,flip,s.property]
    · simp [repr_val,s.property]
  right_inv s := by
    by_cases h : chosen P s
    · simp [h,reprSide]
    · simp [h,reprSide,mate_twice]

theorem rep_card [Fintype T] : Fintype.card (Rep P) = 6 * Fintype.card T := by
  have H := Fintype.card_congr (both P)
  rw [Fintype.card_prod,Fintype.card_bool,occ_card] at H
  omega

def equations : (Rep P → F) →ₗ[F] (Occ T → F) where
  toFun f := sideSum (f ∘ reprSide P)
  map_add' f g := by
    funext s
    simp only [sideSum,triangleSum,Function.comp_apply,Pi.add_apply,Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    funext s
    simp only [sideSum,triangleSum,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,← Finset.mul_sum,mul_sub]

theorem ker_iff (conn : Conn P) (f : Rep P → F) :
    f ∈ LinearMap.ker (equations P) ↔ ∃ z, f = fun _ => z := by
  let g := f ∘ reprSide P
  constructor
  · intro h
    have H (s : Occ T) : triangleSum g s.1 = g s :=
      sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp h) s)
    have K := conn (triangleSum g) (fun t i l li =>
      (H (mark t i l li)).trans ((congrArg f (repr_mate P (mark t i l li)).symm).trans
        (H (mate P (mark t i l li))).symm))
    by_cases hn : Nonempty (Rep P)
    · let u := Classical.choice hn
      refine ⟨triangleSum g u.val.1,funext fun s => ?_⟩
      have e : g s.val = f s := congrArg f (repr_val P s)
      exact e.symm.trans ((H s.val).symm.trans (K _ _))
    exact ⟨0,funext fun s => (hn ⟨s⟩).elim⟩
  · rintro ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext s
    have h : Fintype.card {j : Idx // j ≠ s.1.2} = 3 :=
      (by decide : ∀ i : Fin 4, Fintype.card {j : Fin 4 // j ≠ i} = 3) _
    change (∑ _j : {j : Idx // j ≠ s.1.2}, z) - z = 0
    rw [sum_const,card_univ,h]
    exact (by decide : ∀ z : F, 3 • z - z = 0) z

end CFMPA.Descent.Link
