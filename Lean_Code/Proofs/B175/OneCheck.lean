import Lean_Code.Proofs.B175.Scan
import Lean_Code.Proofs.Sharp.Transfer

/-! A bounded Boolean certificate check, followed by well-founded descent
along genuine face identifications from any local corner to the chosen root. -/
noncomputable section
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMPA.Sharp

variable {T : Type} (P : Pairing T)
theorem one_of_descent (root : Corner T) (depth : Corner T → ℕ)
    (h : ∀ c : Corner T, c ≠ root → ∃ i : Idx, c.2 ≠ i ∧
      depth (P.mate c.1 i,P.label c.1 i c.2) < depth c) : OneVertex P := by
  have H (c : Corner T) : Relation.EqvGen (Along P) c root := by
    induction c using (measure depth).wf.induction with
    | h c ih =>
      by_cases e : c = root
      · rw [e]; exact .refl _
      obtain ⟨i,hi,lt⟩ := h c e
      exact .trans _ _ _ (.rel _ _ (.face c.1 i c.2 hi)) (ih _ lt)
  exact fun x y => .trans _ _ _ (H x) (.symm _ _ (H y))

def cornerIndex (c : Corner (Fin 175)) := c.1.val * 4 + c.2.val

def atIdx (n : ℕ) : Corner (Fin 175) :=
  (⟨n / 4 % 175,Nat.mod_lt _ (by decide)⟩,⟨n % 4,Nat.mod_lt _ (by decide)⟩)

theorem at_index (c : Corner (Fin 175)) : atIdx (cornerIndex c) = c := by
  obtain ⟨⟨t,ht⟩,⟨i,hi⟩⟩ := c
  apply Prod.ext <;> apply Fin.ext <;> dsimp only [atIdx,cornerIndex] <;> omega

def via (P : Pairing (Fin 175)) (table : ℕ → ℕ) (n : ℕ) : Bool :=
  if n == 0 then true else
    let c := atIdx n
    let f : Idx := ⟨table n % 4,Nat.mod_lt _ (by decide)⟩
    !(c.2.val == f.val) &&
      decide (table (cornerIndex (P.mate c.1 f,P.label c.1 f c.2)) / 4 < table n / 4)

theorem one_of_routes (P : Pairing (Fin 175)) (table : ℕ → ℕ)
    (h : ∀ n, n < 700 → via P table n = true) : OneVertex P := by
  apply one_of_descent P (atIdx 0) (fun c => table (cornerIndex c) / 4)
  intro c hc
  have nn : cornerIndex c ≠ 0 := fun e => hc ((at_index c).symm.trans (congrArg atIdx e))
  have h' := h (cornerIndex c) (by unfold cornerIndex;omega)
  simp only [via,beq_iff_eq,if_neg nn,at_index,Bool.and_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne,decide_eq_true_eq] at h'
  exact ⟨_,fun he => h'.1 (congrArg Fin.val he),h'.2⟩

end CFMPA.B175
