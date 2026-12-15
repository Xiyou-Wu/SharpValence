import Lean_Code.Foundations.Shared.Edges
import Mathlib.Data.Fintype.Perm

/-! A flag with two ordered endpoints and two ordered incident faces.
Changing the selected face and traversing the selected face are free
involutions even in an unorientable pairing. -/
noncomputable section
namespace CFMPA.Cover.Ring
open CFMP7 CFMP7.Realization Equiv

abbrev Frame (T : Type) := T × Perm Idx
variable {T : Type} (P : Pairing T)
def flip (w : Frame T) : Frame T := (w.1,w.2 * swap 2 3)
def walkFace (w : Frame T) : Frame T :=
  (P.mate w.1 (w.2 2),P.label w.1 (w.2 2) * w.2)
def step (w : Frame T) : Frame T := flip (walkFace P w)

theorem flip_flip : Function.Involutive (flip (T := T)) := by
  intro w
  simp [flip,mul_assoc]

theorem walk_walk : Function.Involutive (walkFace P) := by
  intro w
  simp only [walkFace,Perm.mul_apply,P.reverse,P.invLabel,← Perm.inv_def,
    inv_mul_cancel_left]

theorem flip_free (w : Frame T) : flip w ≠ w := by
  intro h
  have he := congrArg (fun z : Frame T => z.2 2) h
  change w.2 (swap (2:Idx) 3 2) = w.2 2 at he
  rw [swap_apply_left] at he
  exact w.2.injective.ne (by decide : (3:Idx) ≠ 2) he

theorem walk_free (w : Frame T) : walkFace P w ≠ w := by
  intro h
  exact (P.free w.1 (w.2 2)).elim (fun a => a (congrArg Prod.fst h))
    (fun a => a (congrArg (fun z : Frame T => z.2 2) h))

theorem step_injective : Function.Injective (step P) :=
  flip_flip.injective.comp (walk_walk P).injective

theorem no_reverse (n : ℕ) (w : Frame T) : (step P)^[n] w ≠ flip w := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    match n with
    | 0 => exact (flip_free w).symm
    | 1 => exact flip_flip.injective.ne (walk_free P w)
    | k+2 =>
      intro e
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply'] at e
      have h := flip_flip.injective e
      have u := congrArg (walkFace P) h
      rw [walk_walk P _] at u
      apply ih k (by omega) (step P w)
      exact u.trans (flip_flip (walkFace P w)).symm

def orbit (w : Frame T) : Set (Frame T) :=
  {z | ∃ n : ℕ, (step P)^[n] w = z}

theorem mem_orbit (w : Frame T) : w ∈ orbit P w := ⟨0,rfl⟩

theorem orbit_step [Fintype T] (w : Frame T) : orbit P (step P w) = orbit P w := by
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n+1,Function.iterate_succ_apply _ _ _⟩
  · rintro ⟨n,rfl⟩
    cases n with
    | succ k => exact ⟨k,(Function.iterate_succ_apply _ _ _).symm⟩
    | zero =>
      have hp := Function.minimalPeriod_pos_of_mem_periodicPts ((step_injective P).mem_periodicPts w)
      refine ⟨Function.minimalPeriod (step P) w - 1, ?_⟩
      rw [← Function.iterate_succ_apply, ← Nat.add_one, Nat.sub_add_cancel hp]
      exact Function.isPeriodicPt_minimalPeriod (step P) w

end CFMPA.Cover.Ring
