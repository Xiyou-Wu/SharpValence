import Lean_Code.Proofs.Family.Lengths
import Lean_Code.Proofs.Family.Symmetry
import Lean_Code.Proofs.Family.Match
import Lean_Code.Proofs.Global.Two

/-! R2 §11, lines 2618–2632. Decomposition of the energy at all lengths,
including nonordinary and boundary configurations. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 CFMP7.Cell Spec Global Real

def blockSix (a : Bool) (t : Fin 3) (s v : ℝ) : Six :=
  fun j => if short a t j then s else v

theorem block_sum (a : Bool) (b s v : ℝ) :
    (∑ t, cov b (blockSix a t s v)) =
      (cov b ![s,v,v,v,v,v] + 2 * cov b ![s,s,v,v,v,v]) +
      if a then 2 * (cov b ![s,v,v,v,v,s] - cov b ![s,s,v,v,v,v]) else 0 := by
  have xa : blockSix false 0 s v = ![s,v,v,v,v,v] ∘ permSlot (Equiv.swap 1 2) := by
    funext j; fin_cases j <;> rfl
  have xb : blockSix true 0 s v = ![s,v,v,v,v,v] := by funext j; fin_cases j <;> rfl
  have ya : blockSix false 1 s v = ![s,s,v,v,v,v] := by funext j; fin_cases j <;> rfl
  have za : blockSix false 2 s v = ![s,s,v,v,v,v] := by funext j; fin_cases j <;> rfl
  have yb : blockSix true 1 s v = ![s,v,v,v,v,s] ∘ permSlot (Equiv.swap 1 2) := by
    funext j; fin_cases j <;> rfl
  have zb : blockSix true 2 s v = ![s,v,v,v,v,s] ∘ permSlot (Equiv.swap 1 3) := by
    funext j; fin_cases j <;> rfl
  rw [Fin.sum_univ_three]
  cases a
  · rw [xa,ya,za,cov_perm,if_neg (by decide)]
    ring
  · rw [xb,yb,zb,cov_perm,cov_perm,if_pos rfl]
    ring

variable {n : ℕ} [NeZero n] (w : Word n)

omit [NeZero n] in
theorem pull_six (s v : ℝ) (i : ZMod n) (t : Fin 3) :
    pull (pairing w) (lengths w s v) (i,t) = blockSix (w i) t s v := rfl

theorem energy_affine [Fintype (Edge (pairing w))] (b s v : ℝ) :
    energy (pairing w) (cov b) (lengths w s v) =
      ((n:ℝ) * (cov b ![s,v,v,v,v,v] + 2 * cov b ![s,s,v,v,v,v]) - 2*π*(s+v))
        + 2 * (weight w : ℝ) * (cov b ![s,v,v,v,v,s] - cov b ![s,s,v,v,v,v]) := by
  rw [energy,sum_lengths,Fintype.sum_prod_type]
  simp only [pull_six,block_sum]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul,nsmul_eq_mul,weight]
  ring

theorem ordered (L : Edge (pairing w) → ℝ) (hL : Equations (pairing w) L) :
    L (ofBool w false) < L (ofBool w true) := by
  apply two_lengths_order (pairing w) (twoEdges w) L hL
  change degree (pairing w) (ofBool w true) < degree (pairing w) (ofBool w false)
  rw [degree_eq,degree_eq]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (NeZero.pos _)

def affine (n j : ℕ) (b s v : ℝ) :=
  ((n:ℝ) * (cov b ![s,v,v,v,v,v] + 2 * cov b ![s,s,v,v,v,v]) - 2*π*(s+v))
    + 2 * (j : ℝ) * (cov b ![s,v,v,v,v,s] - cov b ![s,s,v,v,v,v])

theorem affine_minimum (b : ℝ) (L : Edge (pairing w) → ℝ) (hL : Equations (pairing w) L) :
    ∀ x y, 0 ≤ x → 0 ≤ y →
      affine n (weight w) b (L (ofBool w true)) (L (ofBool w false)) ≤
      affine n (weight w) b x y := by
  letI : Fintype (Edge (pairing w)) := Fintype.ofEquiv Bool (twoEdges w).symm
  intro x y hx hy
  unfold affine
  rw [← energy_affine,← energy_affine,lengths_eq]
  refine energy_minimum _ _ L hL.1 hL.2 ?_
  intro e
  change 0 ≤ lengths w x y e
  unfold lengths
  split <;> assumption

theorem weight_exists {j : ℕ} (hj : j ≤ n) : ∃ v : Word n, weight v = j := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (n := j)
    (s := (Finset.univ : Finset (ZMod n))) (by simpa only [Finset.card_univ,ZMod.card] using hj)
  refine ⟨fun i => decide (i ∈ s),?_⟩
  have e : Finset.univ.filter (fun i => decide (i ∈ s) = true) = s := by ext; simp
  exact (congrArg Finset.card e).trans hs

theorem minima (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) (b : ℝ) :
    ∃ s v, 0 < v ∧ v < s ∧ ∀ x y, 0 ≤ x → 0 ≤ y → affine n j b s v ≤ affine n j b x y := by
  obtain ⟨a,rfl⟩ := weight_exists hj
  obtain ⟨L,h,_⟩ := family_main a hn
  have E := geometry_equations _ h
  exact ⟨L (ofBool a true),L (ofBool a false),E.1 _,ordered a L E,affine_minimum a b L E⟩

end CFMPA.Family
