import Lean_Code.Proofs.Quant.Coupling
import Lean_Code.Proofs.Quant.Rule
import Lean_Code.Interfaces.DiskIndex

/-! R2 §5. Both marginals of the radial coupling, and its actual
endpoints, on every sphere. The second component is traversed backwards. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset Law
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}
variable (a : Address w V)

def seedMass (j : Fin 7) := initial (some (false,j))

theorem seedMass_pos (j) : 0 < seedMass j := by
  unfold seedMass
  simp only [initial]
  split <;> norm_num

theorem seedMass_total : ∑ j, seedMass j = 1 := by
  norm_num [seedMass,initial,Fin.sum_univ_succ]
  norm_num [Fin.ext_iff]

def pathLaw (k : Option ℕ) (n) := law a.flow (weight k) n

def branchLaw (s : Bool) (n) (j : Fin 7) :=
  fromEdge a.flow (some (s,j) : Root) n

theorem angle_mixture (n) (f : List (X n) → ℝ) :
    avg (a.pathLaw none n) f = avg (fromEdge a.flow (none : Root) n) f := by
  rw [pathLaw,mixture _ _ (a.good _)]
  change (∑ x : Root, (if root.flow x = none then initial x else 0) * _) = _
  rw [Fintype.sum_option]
  simp [root,initial]

theorem side_mixture (s : Bool) (n) (f : List (X n) → ℝ) :
    avg (a.pathLaw (some s.toNat) n) f =
      ∑ j, seedMass j * avg (a.branchLaw s n j) f := by
  rw [pathLaw,mixture _ _ (a.good _)]
  change (∑ x : Root, (if root.flow x = some s.toNat then initial x else 0) * _) = _
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  cases s <;> simp [root,initial,seedMass,branchLaw]

theorem unit_angle (n) : avg (a.pathLaw none n) (fun _ => 1) = 1 := by
  rw [a.angle_mixture,unit_from]

theorem unit_side (s : Bool) (n) :
    avg (a.pathLaw (some s.toNat) n) (fun _ => 1) = 1 := by
  rw [a.side_mixture]
  simp only [branchLaw,unit_from,mul_one,seedMass_total]

def pairedLaw (n) := couple seedMass (a.branchLaw true n) (a.branchLaw false n)

theorem marginals (n) (f : List (X n) → ℝ) :
    test (a.pairedLaw n) (fun xs _ => f xs) = avg (a.pathLaw (some 1) n) f ∧
    test (a.pairedLaw n) (fun _ ys => f ys) = avg (a.pathLaw (some 0) n) f := by
  rw [pairedLaw,test_couple,test_couple]
  have h (s n j c) : avg (a.branchLaw s n j) (fun _ => c) = c :=
    unit_const _ (unit_from _ _ _) c
  simp only [h]
  exact ⟨(a.side_mixture true n f).symm,(a.side_mixture false n f).symm⟩

theorem unit_pair (n) : test (a.pairedLaw n) (fun _ _ => 1) = 1 :=
  ((a.marginals n (fun _ => 1)).1).trans (a.unit_side true n)

theorem endAt_branch (s n j) {p} (hp : p ∈ a.branchLaw s n j) :
    0 ≤ p.1 ∧ connects a.flow n (a.pole s) p.2 (a.terminal j) := by
  obtain ⟨hn,hc⟩ := conditional a.flow (some (s,j) : Root) n hp
  rw [pole,a.term_eq s,← w.start.center s j]
  exact ⟨hn,hc⟩

theorem paired_paths (n) {p} (hp : p ∈ a.pairedLaw n) :
    0 ≤ p.1 ∧ ∃ j, connects a.flow n (a.pole true) p.2.1 (a.terminal j) ∧
      connects a.flow n (a.pole false) p.2.2 (a.terminal j) ∧
      ∃ s ∈ a.branchLaw true n j, ∃ t ∈ a.branchLaw false n j,
        p.2 = (s.2,t.2) ∧ p.1 = (seedMass j*s.1)*(seedMass j*t.1)/seedMass j := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,hh⟩ := List.mem_flatMap.mp hj
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hh
  obtain ⟨h₁,h₂⟩ := a.endAt_branch true n j hs
  obtain ⟨h₃,h₄⟩ := a.endAt_branch false n j ht
  exact ⟨mul_nonneg (mul_nonneg (seedMass_pos _).le h₁) h₃,j,h₂,h₄,s,hs,t,ht,rfl,
    glue_weight (seedMass_pos _) _ _⟩

end CFMPA.Quant.Physical.Tower.Address
