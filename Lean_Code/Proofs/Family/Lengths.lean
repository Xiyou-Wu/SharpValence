import Lean_Code.Proofs.Family.Edges

/-! R2 §11, coordinates on the two distinguished quotient edges. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 Spec
variable {n : ℕ} [NeZero n] (w : Word n)

def lengths (s v : ℝ) (e : Edge (pairing w)) := if edgeColor w e then s else v

theorem lengths_at (s v : ℝ) (b : Bool) :
    lengths w s v (ofBool w b) = if b then s else v := by
  rw [lengths,edgeColor_ofBool]

theorem lengths_eq (L : Edge (pairing w) → ℝ) :
    lengths w (L (ofBool w true)) (L (ofBool w false)) = L := by
  funext e
  obtain ⟨b,rfl⟩ := (twoEdges w).symm.surjective e
  change lengths w _ _ (ofBool w b) = L (ofBool w b)
  rw [lengths_at]
  cases b <;> rfl

theorem lengths_pos {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (e : Edge (pairing w)) :
    0 < lengths w s v e := by
  unfold lengths
  split <;> assumption

theorem sum_lengths [Fintype (Edge (pairing w))] (s v : ℝ) :
    (∑ e, lengths w s v e) = s + v := by
  rw [← Equiv.sum_comp (twoEdges w).symm (lengths w s v),Fintype.sum_bool]
  change lengths w _ _ (ofBool w true) + lengths w _ _ (ofBool w false) = _
  rw [lengths_at,lengths_at]
  rfl

end CFMPA.Family
