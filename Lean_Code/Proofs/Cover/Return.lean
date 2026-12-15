import Lean_Code.Proofs.Cover.NoFlip
import Lean_Code.Proofs.Cover.Fiber

/-! R2 §3, lines 301–305. A frame cannot return with both incident
faces and both endpoints exchanged, since neither half of the traversal
has a fixed face. Only the single endpoint exchange needs NoFlip. -/
noncomputable section
namespace CFMPA.Cover
open CFMP7 CFMP7.Realization CFMP7.Spec Equiv
variable {T : Type} (P : Pairing T)

theorem noFlip_of_orientable (o : Orientable P) : NoFlip P := by
  obtain ⟨ε,hε⟩ := (orientable_iff_faceSigns P).mp o
  let c : Spec.Edge (Q P) → ℤˣ :=
    Quot.lift (fun u => u.1.2 * (ε u.1.1)⁻¹) (by
      rintro _ _ ⟨⟨t,z⟩,i,j,k,_,_,_⟩
      change z * (ε t)⁻¹ = -z * (Perm.sign (P.label t i))⁻¹ * (ε (P.mate t i))⁻¹
      rw [mul_assoc, ← mul_inv_rev, hε]
      simp)
  intro u hu
  have H : u.1.2 * (ε u.1.1)⁻¹ = -u.1.2 * (ε u.1.1)⁻¹ := congrArg c hu
  have e := mul_right_cancel H
  exact Int.units_ne_iff_eq_neg.mpr e rfl

namespace Ring

def exchange (w : Frame T) : Frame T := (w.1,w.2 * swap 0 1)
theorem exchange_flip (w : Frame T) : exchange (flip w) = flip (exchange w) := by
  have hc : swap (2:Idx) 3 * swap 0 1 = swap 0 1 * swap 2 3 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  simp only [exchange,flip,mul_assoc,hc]

theorem exchange_walk (w : Frame T) : exchange (walkFace P w) = walkFace P (exchange w) := by
  simp [exchange,walkFace,mul_assoc,swap_apply_of_ne_of_ne (by decide : (2:Idx) ≠ 0)
    (by decide : (2:Idx) ≠ 1)]

theorem no_roll (n : ℕ) (w : Frame T) : (step P)^[n] w ≠ flip (exchange w) := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    match n with
    | 0 =>
      intro e
      have h := congrArg (fun z : Frame T => z.2 2) e
      change w.2 2 = w.2 (swap (0:Idx) 1 (swap (2:Idx) 3 2)) at h
      rw [swap_apply_left,swap_apply_of_ne_of_ne (by decide) (by decide)] at h
      exact w.2.injective.ne (by decide : (2:Idx) ≠ 3) h
    | 1 =>
      intro e
      have h : walkFace P w = exchange w := flip_flip.injective e
      have a : P.mate w.1 (w.2 2) = w.1 := congrArg Prod.fst h
      have b : P.label w.1 (w.2 2) (w.2 2) = w.2 (swap (0:Idx) 1 2) :=
        congrArg (fun z : Frame T => z.2 2) h
      rw [swap_apply_of_ne_of_ne (by decide) (by decide)] at b
      exact (P.free _ _).elim (fun ha => ha a) (fun hb => hb b)
    | k+2 =>
      intro e
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply'] at e
      have u := congrArg (walkFace P) (flip_flip.injective e)
      rw [walk_walk P _] at u
      apply ih k (by omega) (step P w)
      rw [step,exchange_flip,flip_flip _,exchange_walk]
      exact u

theorem onSheet_exchange (w : Frame T) : onSheet (exchange w) = swapSheet (onSheet w) := by
  simp [onSheet,exchange,swapSheet,Perm.sign_swap (by decide : (0:Idx) ≠ 1),
    Glue.index_symm (w.2 1) (w.2 0)]

theorem onSheet_flip (w : Frame T) : onSheet (flip w) = swapSheet (onSheet w) := by
  simp [onSheet,flip,swapSheet,Perm.sign_swap (by decide : (2:Idx) ≠ 3),
    swap_apply_of_ne_of_ne (by decide : (0:Idx) ≠ 2) (by decide : (0:Idx) ≠ 3),
    swap_apply_of_ne_of_ne (by decide : (1:Idx) ≠ 2) (by decide : (1:Idx) ≠ 3)]

theorem read_step (w : Frame T) :
    read (Q P) (onSheet (step P w)) = read (Q P) (onSheet w) := by
  rw [← through_two,through_sheet]
  exact (Quot.sound (Across.face (P := Q P) (onSheet w).1 (w.2 2) (w.2 0) (w.2 1)
    (w.2.injective.ne (by decide)) (w.2.injective.ne (by decide))
    (w.2.injective.ne (by decide)))).symm

theorem read_iterate (w : Frame T) (n : ℕ) :
    read (Q P) (onSheet ((step P)^[n] w)) = read (Q P) (onSheet w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',read_step,ih]

theorem returned (h : NoFlip P) {w v : Frame T} (hv : v ∈ orbit P w)
    (hd : down (onSheet v) = down (onSheet w)) : v = w := by
  obtain ⟨n,hn⟩ := hv
  have hl := read_iterate P w n
  rw [hn] at hl
  obtain ⟨s,a⟩ := v
  obtain ⟨t,b⟩ := w
  have ht : s = t := congrArg Prod.fst hd
  subst s
  have ab := a.injective.ne (by decide : (0:Idx) ≠ 1)
  have cd := b.injective.ne (by decide : (0:Idx) ≠ 1)
  rcases same_index ab cd (congrArg Prod.snd hd) with ⟨h0,h1⟩|⟨h0,h1⟩
  · rcases two_orders h0 h1 with e|e
    · rw [e]
    · rw [e] at hn
      exact (no_reverse P n (t,b) hn).elim
  · have c0 : a 0 = (exchange (t,b)).2 0 := h0
    have c1 : a 1 = (exchange (t,b)).2 1 := h1
    rcases two_orders c0 c1 with e|e
    · rw [e] at hl
      change read (Q P) (onSheet (exchange (t,b))) = _ at hl
      rw [onSheet_exchange] at hl
      exact (h _ hl.symm).elim
    · rw [e] at hn
      exact (no_roll P n (t,b) hn).elim

end Ring
end CFMPA.Cover
