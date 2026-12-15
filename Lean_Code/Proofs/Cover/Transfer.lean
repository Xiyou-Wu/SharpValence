import Lean_Code.Proofs.Cover.Quadrilaterals

/-! Barycentric coordinates of a stellar subdivision. At a face or
edge A, the inverse of the affine collapse moves the minimum coordinate
of A from each vertex of A to the fresh vertex z. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}
variable [Fintype V]

def body (S : Surface V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ t ∈ S, ∀ i, x i ≠ 0 → i ∈ t}

structure Move (S T : Surface V) where
  A : Finset V
  z : V
  card : 1 < A.card
  external : z ∉ A
  unused : fresh S z
  missing : ∀ t ∈ T, ∃ i ∈ A, i ∉ t
  unchanged : ∀ t ∈ S, ¬ (↑A : Set V) ⊆ t → t ∈ T
  creates : ∀ t ∈ S, (↑A : Set V) ⊆ t → ∀ i ∈ A, insert z (t \ {i}) ∈ T
  erases : ∀ t ∈ T, ∃ u ∈ S, t ⊆ insert z u ∧ (z ∈ t → (↑A : Set V) ⊆ u)

namespace Move
variable {S T : Surface V} (m : Move S T)

omit [Fintype V] in
theorem nonempty : m.A.Nonempty := Finset.card_pos.mp (by have := m.card;omega)
def n : ℝ := m.A.card
omit [Fintype V] in
theorem pos : 0 < m.n := Nat.cast_pos.mpr (Finset.card_pos.mpr m.nonempty)
def shift (x : V → ℝ) (r : ℝ) : V → ℝ :=
  fun i => x i + (if i = m.z then m.n * r else 0) - (if i ∈ m.A then r else 0)

def low (x : V → ℝ) := m.A.inf' m.nonempty x
def forward (x : V → ℝ) := m.shift x (m.low x)
def back (x : V → ℝ) := m.shift x (-(x m.z / m.n))

omit [Fintype V] in
theorem shift_old {i : V} (hi : i ∈ m.A) (x : V → ℝ) (r : ℝ) :
    m.shift x r i = x i - r := by
  have ne : i ≠ m.z := fun h => m.external (h ▸ hi)
  simp [shift,ne,hi]

omit [Fintype V] in
theorem shift_new (x : V → ℝ) (r : ℝ) : m.shift x r m.z = x m.z + m.n * r := by
  simp [shift,m.external]

theorem original {x : V → ℝ} (hx : x ∈ body S) : x m.z = 0 := by
  obtain ⟨t,ht,hs⟩ := hx.2.2
  exact by_contra fun h => m.unused t ht (hs _ h)

omit [Fintype V] in
theorem restored (x : V → ℝ) : m.back x m.z = 0 := by
  rw [back,shift_new,mul_neg,mul_div_cancel₀ _ m.pos.ne',add_neg_cancel]

omit [Fintype V] in
theorem stable {i : V} (hi : i ∉ m.A) (ne : i ≠ m.z) (x : V → ℝ) (r : ℝ) :
    m.shift x r i = x i := by simp [shift,ne,hi]

theorem total (x : V → ℝ) (r : ℝ) : ∑ i, m.shift x r i = ∑ i, x i := by
  simp only [shift,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem]
  simp [n]

omit [Fintype V] in
theorem undo (x : V → ℝ) (a b : ℝ) (h : a + b = 0) : m.shift (m.shift x a) b = x := by
  funext i
  have H := congrArg (fun z => m.n * z) h
  simp only [mul_add,mul_zero] at H
  unfold shift
  split_ifs <;> linarith

theorem left {x : V → ℝ} (hx : x ∈ body S) : m.back (m.forward x) = x := by
  unfold forward back
  apply m.undo
  rw [shift_new,m.original hx,zero_add,mul_div_cancel_left₀ _ m.pos.ne',add_neg_cancel]

theorem right {x : V → ℝ} (hx : x ∈ body T) : m.forward (m.back x) = x := by
  have h : m.low (m.back x) = x m.z / m.n := by
    apply le_antisymm
    · obtain ⟨t,ht,hs⟩ := hx.2.2
      obtain ⟨i,hi,hn⟩ := m.missing t ht
      have hz : x i = 0 := by_contra fun h => hn (hs _ h)
      refine le_trans (Finset.inf'_le _ hi) ?_
      rw [back,shift_old m hi,hz,zero_sub,neg_neg]
    refine Finset.le_inf' _ _ (fun i hi => ?_)
    rw [back,shift_old m hi,sub_neg_eq_add]
    exact le_add_of_nonneg_left (hx.1 _)
  rw [forward,h,back]
  exact m.undo _ _ _ (neg_add_cancel _)

omit [Fintype V] in
theorem cont_shift (r : (V → ℝ) → ℝ) (hr : Continuous r) :
    Continuous (fun x => m.shift x (r x)) := by
  apply continuous_pi
  intro i
  unfold shift
  split_ifs <;> fun_prop

omit [Fintype V] in
theorem cont_forward : Continuous m.forward := m.cont_shift _
  (Continuous.finset_inf'_apply m.nonempty (fun i _ => continuous_apply i))

omit [Fintype V] in
theorem cont_back : Continuous m.back := m.cont_shift _
  (((continuous_apply _).div_const _).neg)

end Move
end CFMPA.Cover.Stellar
