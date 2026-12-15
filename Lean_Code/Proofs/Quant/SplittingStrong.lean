import Lean_Code.Proofs.Quant.ActualLaw
import Lean_Code.Interfaces.DiskTower

/-! R2 Proposition 5.1. The input is an ordered pair in a marked
tetrahedron. The output includes all finite walk laws and all estimates.
The convention here is G n = vertices born on the passage n → n+1. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.Growing Finset Law
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}

namespace Address
variable (a : Address w V)

structure StrongSplitting : Prop extends a.Splitting where
  on_sphere : ∀ n (x : X n), ∃ i j, Ball.rim (w.stage n).ball i j ∧
    a.src n x = a.code n i ∧ a.dst n x = a.code n j
  over_face : ∀ n (x : X n) y, y ∈ choices a.flow n x →
    ∃ i j z, Ball.face (w.stage (n+1)).ball i j z ∧
      a.code (n+1) i = a.src n x ∧ a.code (n+1) j = a.dst n x ∧
      a.code (n+1) z = a.dst (n+1) y
  stochastic : ∀ n x, a.kernel n x (fun _ => 1) = 1
  common : ∀ n (x y : X n), a.arrow n x = a.arrow n y → a.kernel n x = a.kernel n y
  independent : ∀ k n, a.pathLaw k (n+1) = refineWalks a.flow n (a.pathLaw k n)
  angle : ∀ n, avg (a.pathLaw none n) (fun _ => 1) = 1 ∧
    ∀ q ∈ a.pathLaw none n, 0 ≤ q.1 ∧ connects a.flow n (a.terminal 0) q.2 (a.terminal 6)
  sides : ∀ (s : Bool) n, avg (a.pathLaw (some s.toNat) n) (fun _ => 1) = 1 ∧
    ∀ q ∈ a.pathLaw (some s.toNat) n,
      0 ≤ q.1 ∧ ∃ j, connects a.flow n (a.pole s) q.2 (a.terminal j)
  root_mix : ∀ (s : Bool) n (f : List (X n) → ℝ),
    avg (a.pathLaw (some s.toNat) n) f =
      ∑ j, seedMass j * avg (a.branchLaw s n j) f
  paired_unit : ∀ n, test (a.pairedLaw n) (fun _ _ => 1) = 1
  paired_walks : ∀ n p, p ∈ a.pairedLaw n →
    0 ≤ p.1 ∧ ∃ j, connects a.flow n (a.pole true) p.2.1 (a.terminal j) ∧
      connects a.flow n (a.pole false) p.2.2 (a.terminal j) ∧
      ∃ s ∈ a.branchLaw true n j, ∃ t ∈ a.branchLaw false n j,
        p.2 = (s.2,t.2) ∧ p.1 = (seedMass j*s.1)*(seedMass j*t.1)/seedMass j
  preserved : ∀ n (f : List (X n) → ℝ),
    test (a.pairedLaw n) (fun xs _ => f xs) = avg (a.pathLaw (some 1) n) f ∧
    test (a.pairedLaw n) (fun _ ys => f ys) = avg (a.pathLaw (some 0) n) f
  ticket_count : ∀ k n (x : X n),
    avg (a.pathLaw k n) (fun xs => (xs.count x : ℝ)) = weight k n x
  edge_count : ∀ k n (e : V × V),
    avg (a.pathLaw k n) (fun xs => (@List.count _ instBEqOfDecidableEq e (xs.map (a.arrow n)) : ℝ)) =
      ∑ x, if a.arrow n x = e then weight k n x else 0
  visit_count : ∀ k n m v, v ∈ a.G n → n < m →
    avg (a.pathLaw k m) (fun xs => ((xs.map (a.dst m)).count v : ℝ)) = a.flow.b (weight k) v
  issue_color : ∀ s i k, ∃ x : X 1, a.arrow 1 x = (a.coloredApex s i,a.terminal (CFMPA.Radial.endpt i k)) ∧
    0.028 ≤ radial s 1 x ∧ ∀ y : X 1, dye s i k 1 y = if x = y then 0.028 else 0
  propagate_color : ∀ s i k, a.flow.Good (dye s i k) 1
  subcolor : ∀ s n x, tint s n x ≤ radial s n x
  uncolored : ∀ n c, (∑ v ∈ a.bucket false (n+1) c, a.remainder false v) =
    ∑ v ∈ a.bucket true (n+1) (swapPos (n+1) c), a.remainder true v

theorem strong_splitting : a.StrongSplitting := by
  refine ⟨a.splitting,a.rim,a.detour_face,a.kernel_unit,?_,fun _ _ => rfl,
    fun n => ⟨a.unit_angle n,fun _ => a.angle_paths n⟩,
    fun s n => ⟨a.unit_side s n,fun _ => a.side_paths s n⟩,
    a.side_mixture,a.unit_pair,fun n _ => a.paired_paths n,a.marginals,
    fun k n x => occurrences a.flow _ (a.good k) n x,
    a.edge_expectation,a.vertex_expectation,a.issue,a.good_dye,tint_le,a.remainder_eq⟩
  intro n x y h
  exact a.fixed_rule n (congrArg Prod.fst h) (congrArg Prod.snd h)

end Address

theorem splitting_at {P : Realization.Pairing T} (seven : Seven P) (r : Relabel P (Glue.pairing Q))
    (sheet : Sheet Q) (i j : Idx) (ne : i ≠ j) :
    ∃ w : Tower Q, ∃ c : (w.stage 0).Cell,
      (w.stage 0).tag c = sheet ∧ (w.stage 0).verts c = c.val ∧
      w.start.ang.side true = c.val i ∧ w.start.ang.side false = c.val j ∧
      w.start.ang.c ∈ Set.range c.val ∧ w.start.ang.d ∈ Set.range c.val ∧
      (w.address seven r).StrongSplitting := by
  obtain ⟨w,c,tag,straight,ha,hb,hc,hd⟩ := seeded seven r sheet i j ne
  exact ⟨w,c,tag,straight,ha,hb,hc,hd,(w.address seven r).strong_splitting⟩

end CFMPA.Quant.Physical.Tower
