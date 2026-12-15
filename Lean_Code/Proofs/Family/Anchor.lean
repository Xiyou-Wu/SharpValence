import Lean_Code.Proofs.Family.Recognize

/-! R2 §12. Recover the ordered X tetrahedra without an orientation
assumption on the isomorphism. -/
noncomputable section
namespace CFMPA.Family
open CFMP7
variable {n : ℕ} {w v : Word n} {i : ZMod n}

theorem internal_mate {b : Bool} (h : w i = b) (k : Code) (hk : k < 8) :
    (pairing w).mate (i,tet b k) (miss b k) = (i,tet b (flipCode k)) := by
  have H := face_mate w i k
  rw [step,if_pos hk,h] at H
  exact H

theorem internal_label {b : Bool} (h : w i = b) (k : Code) (hk : k < 8) (r : Fin 3) :
    (pairing w).label (i,tet b k) (miss b k) (vertex b k r) = vertex b (flipCode k) r := by
  have H := face_vertex w i k r
  rw [step,if_pos hk,h] at H
  exact H

theorem exit_X (w : Word n) (i : ZMod n) :
    (pairing w).mate (i,0) 0 = (i+1,if w (i+1) then 0 else 1) := by
  rw [mate_code]
  cases w i <;> change (i+1,tet (w (i+1)) 8) = _ <;> cases w (i+1) <;> rfl

theorem exit_A (h : w i = false) :
    (pairing w).mate (i,0) 1 = (i+1,if w (i+1) then 2 else 1) := by
  rw [mate_code,h]
  change (i+1,tet (w (i+1)) 9) = _
  cases w (i+1) <;> rfl

theorem mate_XZ (w : Word n) (i : ZMod n) :
    (pairing w).mate (i,0) 3 = (i,2) := by
  cases h : w i
  · exact internal_mate h 2 (by decide)
  · exact internal_mate h 2 (by decide)

theorem no_reverse_A (h : w i = false)
    (hm : (pairing w).mate (i,0) 0 = (pairing w).mate (i,0) 1)
    (hl : (pairing w).label (i,0) 0 3 = (pairing w).label (i,0) 1 3) : False := by
  rw [exit_X,exit_A h] at hm
  have hn : w (i+1) = false := by cases he : w (i+1) <;> simp_all
  have h0 := face_vertex w i 10 2
  have h1 := face_vertex w i 11 2
  rw [show step i 10 = i+1 from rfl,hn,h] at h0
  rw [show step i 11 = i+1 from rfl,hn,h] at h1
  have e0 : (pairing w).label (i,0) 0 3 = 2 := h0
  have e1 : (pairing w).label (i,0) 1 3 = 3 := h1
  rw [e0,e1] at hl
  contradiction

theorem fix_from_three (g : Equiv.Perm (Fin 4))
    (h0 : g 0 = 0) (h1 : g 1 = 1) (h2 : g 2 = 2) : g = Equiv.refl _ := by
  have hn : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → j ≠ 2 → j = 3 := by decide
  have h3 := hn (g 3) (h0 ▸ g.injective.ne (by decide : (3:Fin 4) ≠ 0))
    (h1 ▸ g.injective.ne (by decide : (3:Fin 4) ≠ 1))
    (h2 ▸ g.injective.ne (by decide : (3:Fin 4) ≠ 2))
  apply Equiv.ext
  intro u
  fin_cases u <;> first | exact h0 | exact h1 | exact h2 | exact h3

namespace Iso
variable [NeZero n] (F : Iso w v)
theorem anchorA (hn : 2 ≤ n) (h : w i = false) : F.σ (i,0) = Equiv.refl _ := by
  have hv := (F.letter hn i).trans h
  have E := F.shortX hn i 0 2 (by decide)
  rw [h] at E
  let g := F.σ (i,0)
  have he : (g 0 = 0 ∧ g 2 = 2) ∨ (g 0 = 2 ∧ g 2 = 0) := by
    have H : ∀ a b, short false 0 (Glue.index a b) = true →
        (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by decide
    exact H _ _ E
  have hm : (pairing w).mate (i,0) 2 = (pairing w).mate (i,0) 3 :=
    (internal_mate h 0 (by decide)).trans (mate_XZ w i).symm
  have hl : (pairing w).label (i,0) 2 1 = (pairing w).label (i,0) 3 1 :=
    (internal_label h 0 (by decide) 1).trans (internal_label h 2 (by decide) 1).symm
  have M : (pairing v).mate (F.dest i,0) (g 2) = (pairing v).mate (F.dest i,0) (g 3) := by
    rw [← F.imageX,← F.mate,← F.mate,hm]
  have V : (pairing v).label (F.dest i,0) (g 2) (g 1) =
      (pairing v).label (F.dest i,0) (g 3) (g 1) := by
    rw [← F.imageX,← F.label,← F.label,hm,hl]
  have h13 : (g 1 = 1 ∧ g 3 = 3) ∨ (g 1 = 3 ∧ g 3 = 1) := by
    have H : ∀ a b c d : Fin 4, ((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0)) →
        b ≠ a → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
        ((b = 1 ∧ d = 3) ∨ (b = 3 ∧ d = 1)) := by decide
    exact H _ _ _ _ he (g.injective.ne (by decide)) (g.injective.ne (by decide))
      (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))
  have m2 : (pairing v).mate (F.dest i,0) 2 = (F.dest i,2) :=
    internal_mate hv 0 (by decide)
  rcases he with ⟨a,c⟩|⟨a,c⟩ <;> rcases h13 with ⟨b,d⟩|⟨b,d⟩
  · exact fix_from_three g a b c
  · rw [c,d,m2,exit_A hv] at M
    exact (one_ne hn (add_left_cancel ((congrArg Prod.fst M).symm.trans (add_zero _).symm))).elim
  · rw [c,d,exit_X,mate_XZ] at M
    exact (one_ne hn (add_left_cancel ((congrArg Prod.fst M).trans (add_zero _).symm))).elim
  · rw [b,c,d] at V
    rw [c,d] at M
    exact (no_reverse_A hv M V).elim

theorem anchorB (hn : 2 ≤ n) (h : w i = true) : F.σ (i,0) = Equiv.refl _ := by
  have hv := (F.letter hn i).trans h
  have h2 := ((F.local_loop hn i 2).mp ⟨h,rfl⟩).2
  have E := F.shortX hn i 0 1 (by decide)
  rw [h] at E
  have he : (F.σ (i,0) 0 = 0 ∧ F.σ (i,0) 1 = 1) ∨
      (F.σ (i,0) 0 = 1 ∧ F.σ (i,0) 1 = 0) := by
    have H : ∀ a b, a ≠ b → short true 0 (Glue.index a b) = true →
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    exact H _ _ ((F.σ (i,0)).injective.ne (by decide)) E
  rcases he with ⟨a,b⟩|⟨a,b⟩
  · exact fix_from_three _ a b h2
  have m2 : (pairing w).mate (i,0) 2 = (i,1) := internal_mate h 0 (by decide)
  have n2 : (pairing v).mate (F.dest i,0) 2 = (F.dest i,1) := internal_mate hv 0 (by decide)
  have e0 : (pairing w).label (i,0) 2 0 = 1 := internal_label h 0 (by decide) 0
  have e1 : (pairing v).label (F.dest i,0) 2 1 = 3 := internal_label hv 0 (by decide) 1
  have M := F.mate (i,0) 2
  rw [m2,F.imageX,h2,n2] at M
  have V := F.label (i,0) 2 0
  rw [m2,e0,F.imageX,h2,a,e1] at V
  have K := F.mate (i,1) 1
  rw [M,V, (loop_at hn v (F.dest i) 1 3).mpr ⟨hv,rfl,Or.inr rfl⟩,← M] at K
  have Q := ((loop_at hn w i 1 1).mp (F.f.injective K)).2.2
  simp at Q

theorem anchor (hn : 2 ≤ n) (i : ZMod n) : F.σ (i,0) = Equiv.refl _ := by
  cases h : w i
  · exact F.anchorA hn h
  · exact F.anchorB hn h

end Iso
end CFMPA.Family
