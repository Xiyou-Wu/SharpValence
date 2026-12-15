import Lean_Code.Proofs.Descent.Multiplicity
import Lean_Code.Proofs.Family.Valid
import Lean_Code.Proofs.Family.AtVertex
import Lean_Code.Proofs.Family.Construction
import Lean_Code.Proofs.Family.Match

/-! R2 §11–12. Euler characteristic is a topological invariant of the
actual marked connected boundary. The argument counts two-element germ
classes and applies equally to both orientations. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Kernel
  CFMPA.Descent.Germ CFMPA.Review
open scoped Classical

variable {T U : Type} [Fintype T] [Nonempty T] (P : Pairing T)

/-- The Euler count on an arbitrary one-component triangulated boundary.
No assumption on valences, number of global edges, or simplicity of faces. -/
theorem rim_count (hn : NoReturn P) (hc : Conn P) :
    2 ^ (6 * Fintype.card T + 2) =
      Nat.card (Germ.Class (Rim P)) * 2 ^ (4 * Fintype.card T + 2 * Nat.card (Spec.Edge P)) := by
  have H := class_card P hc
  change Nat.card {c : Occ T → F // Valid P c} * Nat.card F =
    Nat.card (Germ.Class (Rim P)) * (Nat.card (Triangle T → F) *
    Nat.card {c : Occ T → F // AtVertex P c}) at H
  have hc' : Nat.card (Triangle T) = 4 * Fintype.card T := by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,mul_comm]
  rw [valid_card P hc,vertex_card P hn,Nat.card_fun,hc',
    show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card],← pow_add] at H
  rw [show 6 * Fintype.card T + 2 = 6 * Fintype.card T + 1 + 1 by omega,pow_succ]
  exact H

variable [Fintype U] [Nonempty U] (Q : Pairing U)

theorem euler (hn : NoReturn P) (hm : NoReturn Q) (hc : Conn P) (e : Rim P ≃ₜ Rim Q) :
    Fintype.card T + Nat.card (Spec.Edge Q) = Fintype.card U + Nat.card (Spec.Edge P) := by
  haveI := conn_to_rim P hc
  have hd := rim_to_conn Q (e.surjective.denseRange.preconnectedSpace e.continuous)
  have he := Nat.card_congr (invariant e)
  have hp := rim_count P hn hc
  have hq := rim_count Q hm hd
  rw [he] at hp
  have H : (2 : ℕ) ^ ((6 * Fintype.card T + 2) +
      (4 * Fintype.card U + 2 * Nat.card (Spec.Edge Q))) =
    2 ^ ((6 * Fintype.card U + 2) + (4 * Fintype.card T + 2 * Nat.card (Spec.Edge P))) := by
    rw [pow_add,pow_add _ (6 * Fintype.card U + 2),hp,hq]
    ring
  have E := Nat.pow_right_injective (by decide : 2 ≤ 2) H
  omega

theorem marked_euler (hn : NoReturn P) (hm : NoReturn Q) (hc : Conn P)
    (e : FixedCore P ≃ₜ FixedCore Q)
    (he : ∀ x, x ∈ boundary (standard_compatible P) ↔ e x ∈ boundary (standard_compatible Q)) :
    Fintype.card T + Nat.card (Spec.Edge Q) = Fintype.card U + Nat.card (Spec.Edge P) :=
  euler P Q hn hm hc (e.subtype he)

open CFMPA.Family
variable {n : ℕ} [NeZero n] (w : Word n)

theorem family_euler (hm : NoReturn Q) (e : Rim (pairing w) ≃ₜ Rim Q) :
    3 * n + Nat.card (Spec.Edge Q) = Fintype.card U + 2 := by
  have H := euler _ Q (noReturn w) hm (family_conn w) e
  rwa [tet_card,Nat.card_congr (twoEdges w),Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at H

theorem family_lower (hm : NoReturn Q) (e : Rim (pairing w) ≃ₜ Rim Q) :
    3 * n ≤ Fintype.card U ∨
      (3 * n = Fintype.card U + 1 ∧ Nat.card (Spec.Edge Q) = 1) := by
  have H := family_euler Q w hm e
  haveI : Finite (Spec.Edge Q) := Finite.of_surjective _ (onto Q)
  haveI : Nonempty (Spec.Edge Q) := ⟨read Q (Classical.ofNonempty,0)⟩
  have hp : 0 < Nat.card (Spec.Edge Q) := Nat.card_pos
  omega

theorem family_size {m : ℕ} [NeZero m] (v : Word m)
    (e : Rim (pairing w) ≃ₜ Rim (pairing v)) : n = m := by
  have H := family_euler _ w (noReturn v) e
  rw [tet_card,Nat.card_congr (twoEdges v),Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at H
  omega

end CFMPA.Descent.Link
