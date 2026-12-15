import Lean_Code.Proofs.Descent.Incidence
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Side constraints for the corner colors on a truncation surface.
At each triangle they use the sum on the two ends of the side. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMPA.Descent.Germ Finset
open scoped Classical
variable {T : Type}

def triangleSum (c : Occ T → F) (a : Triangle T) := ∑ j, c ⟨a,j⟩
def sideSum (c : Occ T → F) (s : Occ T) := triangleSum c s.1 - c s

theorem sideSum_pair (c : Occ T → F) (t : T) (i l j k : Idx)
    (li : l ≠ i) (ji : j ≠ i) (ki : k ≠ i) (jl : j ≠ l) (kl : k ≠ l) (jk : j ≠ k) :
    sideSum c (mark t i l li) = c (mark t i j ji) + c (mark t i k ki) := by
  let a := (t,i)
  let x : {r : Idx // r ≠ a.2} := ⟨l,li⟩
  let y : {r : Idx // r ≠ a.2} := ⟨j,ji⟩
  let z : {r : Idx // r ≠ a.2} := ⟨k,ki⟩
  have xy : x ≠ y := fun h => jl (congrArg Subtype.val h.symm)
  have xz : x ≠ z := fun h => kl (congrArg Subtype.val h.symm)
  have yz : y ≠ z := fun h => jk (congrArg Subtype.val h)
  have he : (univ : Finset {r : Idx // r ≠ a.2}) = {x,y,z} := by
    symm; apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,show Fintype.card {r : Idx // r ≠ a.2} = 3 from
      (by decide : ∀ i : Fin 4, Fintype.card {r : Fin 4 // r ≠ i} = 3) a.2]
    simp [xy,xz,yz]
  change ((∑ r, c ⟨a,r⟩) - c ⟨a,x⟩) = c ⟨a,y⟩ + c ⟨a,z⟩
  rw [he,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton]
  abel

variable (P : Pairing T)
theorem valid_iff (c : Occ T → F) :
    Valid P c ↔ ∀ s, sideSum c s = sideSum c (mate P s) := by
  have H (t : T) (i l j k : Idx) (li : l ≠ i) (ji : j ≠ i) (ki : k ≠ i)
      (jl : j ≠ l) (kl : k ≠ l) (jk : j ≠ k) :
      sideSum c (mark t i l li) = sideSum c (mate P (mark t i l li)) ↔
      c (mark t i j ji) - c (across P t i l j ji) =
      c (mark t i k ki) - c (across P t i l k ki) := by
    let g := P.label t l
    rw [sideSum_pair c t i l j k li ji ki jl kl jk]
    change _ = sideSum c (mark (P.mate t l) (g i) (g l) _) ↔ _
    rw [sideSum_pair c _ (g i) (g l) (g j) (g k)
      (g.injective.ne li) (g.injective.ne ji) (g.injective.ne ki)
      (g.injective.ne jl) (g.injective.ne kl) (g.injective.ne jk)]
    exact (by decide : ∀ a b d e : F, a+b=d+e ↔ a-d=b-e)
      (c (mark t i j ji)) (c (mark t i k ki)) (c (across P t i l j ji)) (c (across P t i l k ki))
  constructor
  · rintro h ⟨⟨t,i⟩,l,li⟩
    obtain ⟨j,k,ji,ki,jl,kl,jk⟩ := (by decide : ∀ i l : Idx, l ≠ i → ∃ j k : Idx,
      j ≠ i ∧ k ≠ i ∧ j ≠ l ∧ k ≠ l ∧ j ≠ k) i l li
    exact (H t i l j k li ji ki jl kl jk).mpr (h t i l li j k ji ki jl kl)
  · intro h t i l li j k ji ki jl kl
    by_cases hjk : j = k
    · subst k; rfl
    exact (H t i l j k li ji ki jl kl hjk).mp (h _)

theorem side_adjoint [Fintype T] (c d : Occ T → F) :
    (∑ s, c s * sideSum d s) = ∑ s, sideSum c s * d s := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  simp only [sideSum, mul_sub,sub_mul,sum_sub_distrib,← sum_mul,← mul_sum,triangleSum]

end CFMPA.Descent.Link
