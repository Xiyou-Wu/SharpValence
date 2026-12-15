import Lean_Code.Proofs.Cover.Basic
import Mathlib.Data.Fintype.Units

/-! Edges and their occurrences in the orientation cover. In particular
the lower bound on valence for the cover needs no endpoint hypothesis.
The converse inequality and the descent of a sum use NoFlip. -/
noncomputable section
namespace CFMPA.Cover
open CFMP7 CFMP7.Spec CFMP7.Realization
open scoped Classical
variable {T : Type} (P : Pairing T)

def above : Spec.Edge P → Set (Spec.Edge (Q P)) :=
  Quot.lift (fun s => {e | ∃ z, read (Q P) ((s.1,z),s.2) = e}) (by
    rintro _ _ ⟨t,i,j,k,ji,ki,jk⟩
    ext e
    have H (z : ℤˣ) : read (Q P) ((t,z),Glue.index j k) =
        read (Q P) ((P.mate t i, -z * (Equiv.Perm.sign (P.label t i))⁻¹),
          Glue.index (P.label t i j) (P.label t i k)) :=
      Quot.sound (Across.face (P := Q P) (t,z) i j k ji ki jk)
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,(H z).symm⟩
    · rintro ⟨z,rfl⟩
      refine ⟨-(z * Equiv.Perm.sign (P.label t i)), ?_⟩
      dsimp only
      rw [H,neg_neg,mul_inv_cancel_right])

theorem mem_above (e : Spec.Edge (Q P)) : e ∈ above P (proj P e) := by
  obtain ⟨u,rfl⟩ := onto _ e
  exact ⟨u.1.2,rfl⟩

theorem proj_surjective : Function.Surjective (proj P) := by
  intro e
  obtain ⟨s,rfl⟩ := onto _ e
  exact ⟨read (Q P) ((s.1,1),s.2),rfl⟩

theorem lift_slot (e : Spec.Edge (Q P)) (s : SlotAt T) (hs : read P s = proj P e) :
    ∃ z, read (Q P) ((s.1,z),s.2) = e := by
  have H := mem_above P e
  rw [← hs] at H
  exact H

theorem proj_eq {e e' : Spec.Edge (Q P)} :
    proj P e = proj P e' ↔ e = e' ∨ deck P e = e' := by
  constructor
  · obtain ⟨⟨⟨t,z⟩,k⟩,rfl⟩ := onto _ e
    intro he
    obtain ⟨w,rfl⟩ := lift_slot P e' (t,k) he
    by_cases hw : w = z
    · left; subst w; rfl
    · right
      rw [Int.units_ne_iff_eq_neg.mp hw]; rfl
  · rintro (rfl|rfl)
    · rfl
    · exact (proj_deck _ _).symm

theorem down_inj (h : NoFlip P) {u v : SlotAt (T × ℤˣ)}
    (he : read (Q P) u = read (Q P) v) (hd : down u = down v) : u = v := by
  obtain ⟨⟨t,z⟩,i⟩ := u
  obtain ⟨⟨s,w⟩,j⟩ := v
  change (t,i) = (s,j) at hd
  cases hd
  by_cases hw : w = z
  · rw [hw]
  rw [Int.units_ne_iff_eq_neg.mp hw] at he
  exact (h _ he).elim

variable [Fintype T]

theorem slots_proj (e : Spec.Edge (Q P)) :
    (slots (Q P) e).image down = slots P (proj P e) := by
  ext s
  simp only [Finset.mem_image,slots, Finset.mem_filter, Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,h,rfl⟩
    exact congrArg (proj P) h
  · intro hs
    obtain ⟨z,hz⟩ := lift_slot P e s hs
    exact ⟨((s.1,z),s.2),hz,rfl⟩

theorem degree_le (e : Spec.Edge (Q P)) :
    degree P (proj P e) ≤ degree (Q P) e := by
  unfold degree
  rw [← slots_proj]
  exact Finset.card_image_le

theorem seven (h : Seven P) : Seven (Q P) :=
  fun e => (h _).trans (degree_le P e)

theorem down_injOn (h : NoFlip P) (e : Spec.Edge (Q P)) :
    Set.InjOn (down (T := T)) ↑(slots (Q P) e) := by
  intro u hu v hv
  exact down_inj P h ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

theorem degree_eq (h : NoFlip P) (e : Spec.Edge (Q P)) :
    degree (Q P) e = degree P (proj P e) := by
  unfold degree
  rw [← slots_proj,Finset.card_image_of_injOn (down_injOn P h e)]

theorem sum_slots (h : NoFlip P) (e : Spec.Edge (Q P)) {M : Type*} [AddCommMonoid M]
    (f : SlotAt T → M) :
    (∑ u ∈ slots (Q P) e, f (down u)) = ∑ s ∈ slots P (proj P e), f s := by
  rw [← slots_proj,Finset.sum_image (down_injOn P h e)]

end CFMPA.Cover
