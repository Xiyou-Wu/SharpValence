import Lean_Code.Proofs.Family.Anchor

/-! R2 §12. Full classification of combinatorial isomorphisms. -/
noncomputable section
namespace CFMPA.Family
open CFMP7
variable {n : ℕ} {w v : Word n}

def facePerm (b c : Bool) (k : Code) :=
  (Glue.chartEquiv (miss b k)).symm.trans
    ((Equiv.optionCongr (move b c k)).trans (Glue.chartEquiv (miss c (flipCode k))))

theorem label_code (w : Word n) (i : ZMod n) (t : Fin 3) (u : Fin 4) :
    (pairing w).label (i,t) u =
      facePerm (w i) (w (step i (code (w i) t u))) (code (w i) t u) := by
  have H : ∀ b t u, miss b (code b t u) = u := by decide
  unfold facePerm
  rw [H]
  rfl

theorem step_add (k i : ZMod n) (a : Code) : step (i+k) a = step i a + k := by
  unfold step
  split
  · rfl
  · split <;> abel

def Shift (w v : Word n) (k : ZMod n) := ∀ i, v (i+k) = w i

def rotate (k : ZMod n) (h : Shift w v k) : Iso w v where
  f := Equiv.prodCongr (Equiv.addRight k) (Equiv.refl _)
  σ _ := Equiv.refl _
  mate := by
    rintro ⟨i,t⟩ u
    change (((pairing w).mate (i,t) u).1+k, ((pairing w).mate (i,t) u).2) =
      (pairing v).mate (i+k,t) u
    rw [mate_code,mate_code,h i,step_add,h]
  label := by
    rintro ⟨i,t⟩ u j
    change (pairing w).label (i,t) u j = (pairing v).label (i+k,t) u j
    rw [label_code,label_code,h i,step_add,h]

namespace Iso
variable [NeZero n] (F : Iso w v)
theorem propagate (hn : 2 ≤ n) (i : ZMod n) (t : Fin 3) (u : Fin 4)
    (ht : F.f (i,t) = (F.dest i,t)) (hs : F.σ (i,t) = Equiv.refl _)
    (hk : code (w i) t u < 8) :
    let a := tet (w i) (flipCode (code (w i) t u))
    F.f (i,a) = (F.dest i,a) ∧ F.σ (i,a) = Equiv.refl _ := by
  have H := F.mate (i,t) u
  have G := F.label (i,t) u
  rw [ht,hs,Equiv.refl_apply,mate_code,mate_code,F.letter hn,
    (step_eq hn _ _).mpr hk,(step_eq hn _ _).mpr hk,F.letter hn] at H
  refine ⟨H,?_⟩
  apply Equiv.ext
  intro j
  obtain ⟨l,rfl⟩ := ((pairing w).label (i,t) u).surjective j
  specialize G l
  simp only [ht,hs,Equiv.refl_apply,mate_code,label_code,F.letter hn,
    (step_eq hn i _).mpr hk,(step_eq hn (F.dest i) _).mpr hk] at G
  rw [Equiv.refl_apply,label_code,(step_eq hn _ _).mpr hk]
  exact G

theorem imageZ (hn : 2 ≤ n) (i : ZMod n) :
    F.f (i,2) = (F.dest i,2) ∧ F.σ (i,2) = Equiv.refl _ := by
  have H := F.propagate hn i 0 3 (F.imageX i) (F.anchor hn i)
    (by cases w i <;> decide)
  cases h : w i <;> rw [h] at H <;> exact H

theorem imageY (hn : 2 ≤ n) (i : ZMod n) :
    F.f (i,1) = (F.dest i,1) ∧ F.σ (i,1) = Equiv.refl _ := by
  cases h : w i with
  | false =>
    have H := F.propagate hn i 2 2 (F.imageZ hn i).1 (F.imageZ hn i).2 (by rw [h]; decide)
    rw [h] at H
    exact H
  | true =>
    have H := F.propagate hn i 0 2 (F.imageX i) (F.anchor hn i) (by rw [h]; decide)
    rw [h] at H
    exact H

theorem image (hn : 2 ≤ n) (i : ZMod n) (t : Fin 3) :
    F.f (i,t) = (F.dest i,t) ∧ F.σ (i,t) = Equiv.refl _ := by
  fin_cases t
  · exact ⟨F.imageX i,F.anchor hn i⟩
  · exact F.imageY hn i
  · exact F.imageZ hn i

theorem dest_add (hn : 2 ≤ n) (i : ZMod n) : F.dest i = i + F.dest 0 := by
  have H : ∀ a, F.dest (a+1) = F.dest a + 1 := by
    intro a
    have e := F.mate (a,0) 0
    rw [F.anchor hn,Equiv.refl_apply,F.imageX,exit_X,exit_X,(F.image hn _ _).1] at e
    exact congrArg Prod.fst e
  have K : F.dest i - i = F.dest 0 - 0 := const_zmod (fun a => F.dest a - a)
    (fun a => by dsimp only; rw [H]; abel) i
  rw [sub_zero] at K
  exact (sub_eq_iff_eq_add.mp K).trans (add_comm _ _)

theorem shift (hn : 2 ≤ n) : Shift w v (F.dest 0) := by
  intro i
  rw [← F.dest_add hn,F.letter hn]

theorem eq_rotate (hn : 2 ≤ n) : F = rotate (F.dest 0) (F.shift hn) := by
  apply Iso.ext
  · apply Equiv.ext
    rintro ⟨i,t⟩
    rw [(F.image hn i t).1,F.dest_add hn]
    rfl
  · funext t
    exact (F.image hn t.1 t.2).2

end Iso

def rotationEquiv [NeZero n] (hn : 2 ≤ n) (w v : Word n) :
    Iso w v ≃ {k // Shift w v k} where
  toFun F := ⟨F.dest 0,F.shift hn⟩
  invFun k := rotate k.1 k.2
  left_inv F := (F.eq_rotate hn).symm
  right_inv k := Subtype.ext (zero_add k.1)

theorem iso_iff_shift [NeZero n] (hn : 2 ≤ n) (w v : Word n) :
    Nonempty (Iso w v) ↔ ∃ k, Shift w v k :=
  ⟨fun ⟨F⟩ => ⟨F.dest 0,F.shift hn⟩,fun ⟨k,h⟩ => ⟨rotate k h⟩⟩

end CFMPA.Family
