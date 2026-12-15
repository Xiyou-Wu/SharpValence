import Lean_Code.Proofs.Family.Iso

/-! R2 §12. Loop neighbours are intrinsic, including across both possible
transitions. The argument is local and works also for n = 2. -/
noncomputable section
namespace CFMPA.Family
open CFMP7
variable {n : ℕ} [NeZero n] {w v : Word n}

omit [NeZero n] in
theorem one_ne (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have H := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at H
  contradiction

omit [NeZero n] in
theorem mate_code (w : Word n) (i : ZMod n) (t : Fin 3) (u : Fin 4) :
    (pairing w).mate (i,t) u =
      (step i (code (w i) t u), tet (w (step i (code (w i) t u))) (flipCode (code (w i) t u))) := rfl

theorem step_eq (hn : 2 ≤ n) (i : ZMod n) (k : Code) : step i k = i ↔ k < 8 := by
  unfold step
  split
  · simp_all
  · split <;> simp_all [one_ne hn]

def Loop (w : Word n) (t : Tet n) := ∃ u, (pairing w).mate t u = t

theorem loop_at (hn : 2 ≤ n) (w : Word n) (i : ZMod n) (t : Fin 3) (u : Fin 4) :
    (pairing w).mate (i,t) u = (i,t) ↔
      w i = true ∧ t = 1 ∧ (u = 2 ∨ u = 3) := by
  have H : ∀ b t u, (code b t u < 8 ∧ tet b (flipCode (code b t u)) = t) ↔
      b = true ∧ t = 1 ∧ (u = 2 ∨ u = 3) := by decide
  rw [mate_code,Prod.mk.injEq, ← H]
  by_cases e : step i (code (w i) t u) = i
  · rw [e]
    simp [(step_eq hn _ _).mp e]
  · simp [e,mt (step_eq hn _ _).mpr e]

theorem loop_iff (hn : 2 ≤ n) (w : Word n) (i : ZMod n) (t : Fin 3) :
    Loop w (i,t) ↔ w i = true ∧ t = 1 := by
  constructor
  · rintro ⟨u,h⟩
    exact ((loop_at hn w i t u).mp h).imp_right And.left
  · rintro ⟨a,b⟩
    exact ⟨2,(loop_at hn w i t 2).mpr ⟨a,b,Or.inl rfl⟩⟩

theorem loop_next (hn : 2 ≤ n) (w : Word n) (i : ZMod n) (u : Fin 4) :
    Loop w ((pairing w).mate (i,0) u) ↔ w i = true ∧ u = 2 := by
  have H : ∀ b c u, (code b 0 u < 8 → c = b) →
      ((c = true ∧ tet c (flipCode (code b 0 u)) = 1) ↔ b = true ∧ u = 2) := by decide
  rw [mate_code,loop_iff hn]
  exact H _ _ _ (fun h => by rw [(step_eq hn _ _).mpr h])

namespace Iso
variable (F : Iso w v)
omit [NeZero n] in
theorem loop_map (t : Tet n) : Loop w t ↔ Loop v (F.f t) := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨F.σ t u, (F.mate t u).symm.trans (congrArg F.f h)⟩
  · rintro ⟨u,h⟩
    obtain ⟨j,rfl⟩ := (F.σ t).surjective u
    exact ⟨j,F.f.injective ((F.mate t j).trans h)⟩

def dest (i : ZMod n) := (F.f (i,0)).1

theorem imageX (i : ZMod n) : F.f (i,0) = (F.dest i,0) :=
  Prod.ext rfl ((F.isX (i,0)).mpr rfl)

theorem local_loop (hn : 2 ≤ n) (i : ZMod n) (u : Fin 4) :
    (w i = true ∧ u = 2) ↔ v (F.dest i) = true ∧ F.σ (i,0) u = 2 := by
  rw [← loop_next hn, F.loop_map, F.mate, F.imageX, loop_next hn]

theorem letter (hn : 2 ≤ n) (i : ZMod n) : v (F.dest i) = w i := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (F.σ (i,0)).surjective 2
    exact ((F.local_loop hn i u).mpr ⟨h,hu⟩).1
  · intro h
    exact ((F.local_loop hn i 2).mp ⟨h,rfl⟩).1

theorem shortX (hn : 2 ≤ n) (i : ZMod n) (j k : Fin 4) (ne : j ≠ k) :
    short (w i) 0 (Glue.index (F.σ (i,0) j) (F.σ (i,0) k)) = short (w i) 0 (Glue.index j k) := by
  have h := F.short_map (i,0) j k ne
  rw [F.imageX] at h
  simpa only [F.letter hn] using h
end Iso
end CFMPA.Family
