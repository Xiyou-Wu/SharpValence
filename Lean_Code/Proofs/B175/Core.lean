import Lean_Code.Proofs.B175.Degree

/-! Interface to the finite checks. The tag is constant across the actual
face maps. A descent in a spanning tree proves the converse, without any
pairwise enumeration. Two bounded arrays witness exact inverse bijections
between a fibre and its claimed list of lifted local occurrences. -/
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
open scoped Classical
set_option maxHeartbeats 1000000

theorem deg_info (q : Label) : 6 ≤ deg q ∧ deg q ≤ 83 ∧ (pickNat q 0).1.val ≠ 174 := by
  have H := all_label checkDegree_ok q
  unfold checkDegree at H
  have E : (⟨q.val%147,Nat.mod_lt _ (by decide)⟩ : Label) = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  rw [E] at H
  exact of_decide_eq_true H

theorem deg_le (q : Label) : deg q ≤ 83 := (deg_info q).2.1

theorem step_read (s : Slot) (i : Idx) (hi : first s ≠ i) (hj : second s ≠ i) :
    read P s = read P (across s i) := by
  have H : ∀ a : Fin 6, (CFMP7.Slot.endpoints a).1 ≠ (CFMP7.Slot.endpoints a).2 := by decide
  have E : ∀ a : Fin 6, Glue.index (CFMP7.Slot.endpoints a).1 (CFMP7.Slot.endpoints a).2 = a := by decide
  have h := Quot.sound (Across.face (P := P) s.1 i (first s) (second s) hi hj (H s.2))
  unfold first second at h
  rw [E,Prod.mk.eta] at h
  exact h

theorem step_tag (h : RangeOK checkTag 0 1050) (s : Slot) (i : Idx)
    (hi : first s ≠ i) (hj : second s ≠ i) : tag s = tag (across s i) := by
  have H := all_slot h s
  unfold checkTag at H
  rw [slot_index] at H
  simp only [Bool.and_eq_true] at H
  have he : checkStep s i = true := by
    fin_cases i
    · exact H.1.1.1
    · exact H.1.1.2
    · exact H.1.2
    · exact H.2
  exact of_decide_eq_true he hi hj

theorem across_tag (h : RangeOK checkTag 0 1050) (s t : Slot) (a : Across P s t) :
    tag s = tag t := by
  cases a with
  | face b i j k ji ki jk =>
    have H := step_tag h (b,Glue.index j k) i
    have H' : ∀ j k : Idx, j ≠ k →
        CFMP7.Slot.endpoints (Glue.index j k) = (j,k) ∨
        CFMP7.Slot.endpoints (Glue.index j k) = (k,j) := by decide
    dsimp only [across,first,second] at H
    rcases H' j k jk with e | e
    · rw [e] at H
      exact H ji ki
    · rw [e] at H
      rw [Glue.index_symm (P.label b i j)]
      exact H ki ji

theorem left_ok (h : RangeOK checkLeft 0 1050) (s : Slot) :
    validTag (tag s) ∧ rank s < deg (tag s).1 ∧ select (tag s) (rank s) = s := by
  have H := all_slot h s
  unfold checkLeft at H
  unfold validTag
  rw [slot_index] at H
  exact of_decide_eq_true H

theorem right_ok (h : RangeOK checkRight 0 147) (c : Tag) (hc : validTag c)
    (j : ℕ) (hj : j < deg c.1) :
    tag (select c j) = c ∧ rank (select c j) = j ∧
    (drop (select c j).1, (select c j).2) = pickNat c.1 j := by
  obtain ⟨q,k⟩ := c
  have H := all_label h q
  unfold checkRight at H
  have E : (⟨q.val%147,Nat.mod_lt _ (by decide)⟩ : Label) = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  rw [E] at H
  dsimp only at H
  have h1 := scan_sound H k (Nat.zero_le _) (by rw [zero_add]; exact hc)
  have h2 := scan_sound h1 j (Nat.zero_le _) (by rw [zero_add]; exact hj)
  exact of_decide_eq_true h2

theorem descent (h : RangeOK checkTree 0 1050) (s : Slot) :
    rank s = 0 ∨ first s ≠ route s ∧ second s ≠ route s ∧
      height (across s (route s)) < height s := by
  have H := all_slot h s
  unfold checkTree at H
  rw [slot_index] at H
  exact of_decide_eq_true H

theorem to_root (h1 : RangeOK checkLeft 0 1050) (ht : RangeOK checkTag 0 1050)
    (hd : RangeOK checkTree 0 1050) (s : Slot) :
    read P s = read P (select (tag s) 0) := by
  induction s using WellFounded.induction (measure height).wf with
  | h s ih =>
    rcases descent hd s with e | ⟨hi,hj,smaller⟩
    · rw [← e,(left_ok h1 s).2.2]
    · rw [step_tag ht s _ hi hj]
      exact (step_read s _ hi hj).trans (ih _ smaller)

end CFMPA.B175
