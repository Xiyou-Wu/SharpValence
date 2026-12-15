import Lean_Code.Proofs.Cover.Rotation
import Lean_Code.Proofs.Cover.Splitting
import Lean_Code.Interfaces.TowerStart

/-! R2 §8, lines 1869–1878. The sum of throughputs of disjoint angular
flows and the augmented weights that include one unit per equatorial vertex. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis Real Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T W : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}

namespace Address
variable {w : Tower Q} {x y : (w.stage 0).V} {d : ℕ} {r : Belt (w.stage 0).ball x y d}
    (a : w.Address W) (c : r.Circuit)


def unionMass (v : W) := ∑ i, a.angular (c.start i) v

def equator (r : Belt (w.stage 0).ball x y d) : Fin d ↪ W where
  toFun i := a.code 0 (r.p i.val)
  inj' i j h := Fin.ext (r.inj _ _ i.isLt j.isLt ((a.code 0).injective h))

def beltSet (r : Belt (w.stage 0).ball x y d) : Finset W := univ.map (a.equator r)

def totalMass (v : W) := (if v ∈ a.beltSet r then (1:ℝ) else 0) + a.unionMass c v

theorem union_nonneg (v : W) : 0 ≤ a.unionMass c v :=
  sum_nonneg fun i _ => ((a.reseed (c.start i)).good none).nonneg v

theorem total_nonneg (v : W) : 0 ≤ a.totalMass c v :=
  add_nonneg (by split <;> norm_num) (a.union_nonneg c v)

theorem union_square_eq (v : W) : (a.unionMass c v)^2 =
    ∑ i, (a.angular (c.start i) v)^2 := by
  by_cases hv : ∃ i, a.angular (c.start i) v ≠ 0
  · obtain ⟨i,hi⟩ := hv
    have hz (j) (ne : j ≠ i) : a.angular (c.start j) v = 0 := by
      by_contra he
      exact Set.disjoint_left.mp (a.angular_disjoint (c.apart ne)) he hi
    unfold unionMass
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ => hz j),
      sum_eq_single_of_mem i (mem_univ _) (fun j _ h => by rw [hz j h];norm_num)]
  push Not at hv
  simp [unionMass,hv]

theorem union_square (s : Finset W) : ∑ v ∈ s, (a.unionMass c v)^2 ≤ d*Astar := by
  simp_rw [a.union_square_eq]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => (a.reseed (c.start i)).square none angular_budget s) ?_
  simp

theorem union_old (u : (w.stage 0).V) : a.unionMass c (a.code 0 u) = 0 := by
  apply sum_eq_zero
  intro i _
  by_contra he
  obtain ⟨n,hv,_⟩ := (a.reseed (c.start i)).served he
  exact a.fresh w n hv u rfl

theorem total_square (s : Finset W) : ∑ v ∈ s, (a.totalMass c v)^2 ≤ d*(1+Astar) := by
  have he (v : W) : (a.totalMass c v)^2 =
      (if v ∈ a.beltSet r then (1:ℝ) else 0) + (a.unionMass c v)^2 := by
    unfold totalMass
    by_cases h : v ∈ a.beltSet r
    · obtain ⟨i,_,rfl⟩ := mem_map.mp h
      rw [if_pos h]
      change (1 + a.unionMass c (a.code 0 (r.p i.val)))^2 = _
      rw [a.union_old c];norm_num [equator,a.union_old]
    simp [h]
  simp_rw [he]
  rw [sum_add_distrib,←sum_filter,mul_add,mul_one]
  refine add_le_add ?_ (a.union_square c s)
  have hc : (s.filter (· ∈ a.beltSet r)).card ≤ d := by
    have h := card_le_card (show s.filter (· ∈ a.beltSet r) ⊆ a.beltSet r from
      fun _ hh => (mem_filter.mp hh).2)
    simpa [beltSet] using h
  simpa using hc

theorem angular_cap (i n v) (h : v ∈ a.G n) :
    a.angular (c.start i) v ≤ 0.212*0.46^n :=
  (a.reseed (c.start i)).physical_cap none _ _ h

theorem union_budget : Summable (fun v => (a.unionMass c v)^2) ∧
    ∑' v, (a.unionMass c v)^2 ≤ d*Astar :=
  ⟨summable_of_sum_le (fun _ => sq_nonneg _) (a.union_square c),
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (a.union_square c)⟩

end Address
end CFMPA.Quant.Physical.Tower

