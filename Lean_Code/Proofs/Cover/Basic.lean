import Lean_Code.Foundations.Geometry.Orientation

/-! The orientation double cover in the original vertex labels. The sign of
the four-label transport controls the sheet change. -/
noncomputable section
namespace CFMPA.Cover
open CFMP7 CFMP7.Spec CFMP7.Realization
open Equiv

variable {T : Type} (P : Pairing T)

def Q : Pairing (T × ℤˣ) where
  mate u i := (P.mate u.1 i, -u.2 * (Perm.sign (P.label u.1 i))⁻¹)
  label u i := P.label u.1 i
  reverse u i := by
    refine Prod.ext (P.reverse _ _) ?_
    dsimp only
    rw [P.invLabel, ← Perm.inv_def, map_inv, inv_inv, ← neg_mul, neg_neg, inv_mul_cancel_right]
  invLabel u i := P.invLabel _ _
  free u i := (P.free u.1 i).imp (fun h e => h (congrArg Prod.fst e)) id

theorem mate_fst (u : T × ℤˣ) (i : Idx) : ((Q P).mate u i).1 = P.mate u.1 i := rfl
theorem label (u : T × ℤˣ) (i : Idx) : (Q P).label u i = P.label u.1 i := rfl

theorem orientable : Orientable (Q P) := by
  apply (orientable_iff_faceSigns _).mpr
  exact ⟨Prod.snd, fun u i => inv_mul_cancel_right _ _⟩

def down (u : SlotAt (T × ℤˣ)) : SlotAt T := (u.1.1,u.2)
def swapSheet (u : SlotAt (T × ℤˣ)) : SlotAt (T × ℤˣ) := ((u.1.1,-u.1.2),u.2)
theorem swap_twice (u : SlotAt (T × ℤˣ)) : swapSheet (swapSheet u) = u := by
  simp [swapSheet]

def proj : Spec.Edge (Q P) → Spec.Edge P :=
  Quot.lift (fun s => read P (down s)) (by
    rintro _ _ ⟨u,i,j,k,ji,ki,jk⟩
    exact Quot.sound (Across.face (P := P) u.1 i j k ji ki jk))

theorem proj_read (u : SlotAt (T × ℤˣ)) :
    proj P (read (Q P) u) = read P (down u) := rfl

def deck : Spec.Edge (Q P) → Spec.Edge (Q P) :=
  Quot.lift (fun s => read (Q P) (swapSheet s)) (by
    rintro _ _ ⟨u,i,j,k,ji,ki,jk⟩
    have H := Quot.sound (Across.face (P := Q P) (u.1,-u.2) i j k ji ki jk)
    simpa only [Q, swapSheet, Spec.read, neg_mul, neg_neg] using H)

theorem deck_read (u : SlotAt (T × ℤˣ)) :
    deck P (read (Q P) u) = read (Q P) (swapSheet u) := rfl

theorem deck_deck (e : Spec.Edge (Q P)) : deck P (deck P e) = e := by
  obtain ⟨u,rfl⟩ := onto _ e
  rw [deck_read,deck_read,swap_twice]

theorem proj_deck (e : Spec.Edge (Q P)) : proj P (deck P e) = proj P e := by
  obtain ⟨u,rfl⟩ := onto _ e
  rfl

/-- Triviality of the orientation character on the local edge cycles. -/
def NoFlip : Prop := ∀ u, read (Q P) u ≠ read (Q P) (swapSheet u)

end CFMPA.Cover

