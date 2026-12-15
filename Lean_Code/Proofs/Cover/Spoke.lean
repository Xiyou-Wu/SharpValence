import Lean_Code.Proofs.Cover.Cycle

/-! R2 Lemma 9-valence (lines 2751–2777). The two intervals on either side of
a face are different occurrences even when the matched tetrahedron is itself.
The sum around an edge is invariant under a one-sector shift. -/
noncomputable section
namespace CFMPA.Cover
open CFMP7 CFMP7.Realization CFMP7.Spec
variable {T : Type} [Fintype T] (P : Pairing T)
namespace Ring

theorem pos_step_ne (hf : NoFlip P) (w : Frame T) (hd : 2 ≤ degree P (root P w)) :
    pos w ≠ pos (step P w) := by
  rw [degree_period P hf] at hd
  intro h
  have H : 0 = (1:ℕ) := visit_inj P hf w (Finset.mem_range.mpr (by omega : 0 < _))
    (Finset.mem_range.mpr (by omega : 1 < _)) h
  exact Nat.zero_ne_one H

omit [Fintype T] in
theorem pos_flip (w : Frame T) : pos (flip w) = pos w := by
  rw [pos,onSheet_flip]; rfl

theorem pos_walkFace_ne (hf : NoFlip P) (hd : ∀ e, 9 ≤ degree P e) (w : Frame T) :
    pos w ≠ pos (walkFace P w) := by
  have H := pos_step_ne P hf w ((by decide : 2 ≤ 9).trans (hd _))
  rwa [step,pos_flip] at H

theorem sum_step (hf : NoFlip P) (w : Frame T) (f : Frame T → ℝ) :
    (∑ n ∈ Finset.range (degree P (root P w)), f (step P ((step P)^[n] w))) =
      ∑ n ∈ Finset.range (degree P (root P w)), f ((step P)^[n] w) := by
  let g := fun n : ℕ => f ((step P)^[n] w)
  let d := degree P (root P w)
  have hc : g d = g 0 := congrArg f (cycle P hf w)
  have eq := (Finset.sum_range_succ' g d).symm.trans (Finset.sum_range_succ g d)
  rw [hc] at eq
  simp only [← Function.iterate_succ_apply']
  exact add_right_cancel eq

end Ring
open Ring

theorem across_ne (hf : NoFlip P) {u v : SlotAt T} (h : Across P u v)
    (hd : 2 ≤ degree P (read P u)) : u ≠ v := by
  obtain ⟨t,i,j,k,ji,ki,jk⟩ := h
  obtain ⟨a,a0,a1⟩ := ordered_frame j k jk
  let w : Frame T := (t,a)
  have hw : pos w = (t,Glue.index j k) := by simp only [w,pos,down,onSheet,a0,a1]
  have hw' : pos (through P w i) =
      (P.mate t i,Glue.index (P.label t i j) (P.label t i k)) := by
    rw [pos,through_sheet]
    simp only [down,Q,w,onSheet,a0,a1]
  intro he
  have e := hw.trans (he.trans hw'.symm)
  rcases incident w (a0 ▸ ji : w.2 0 ≠ i) (a1 ▸ ki : w.2 1 ≠ i) with h2|h3
  · rw [← h2,through_two] at e
    exact pos_step_ne P hf w (by rw [root,hw]; exact hd) e
  · apply pos_step_ne P hf (through P w i) (by rw [root,← e,hw]; exact hd)
    rw [← h3,through_three]
    rw [← h3] at e
    exact e.symm

end CFMPA.Cover
