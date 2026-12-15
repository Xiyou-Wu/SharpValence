import Lean_Code.Proofs.Quant.CycleCap

/-! R2 §8, L1889–1902. Physical estimates on both cyclic lists. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle.Frame.Placement
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} {D : Size}
variable {fr : Frame w D} (a : Placement fr V)

def pole (s : Bool) := a.code 0 (w.start.ang.side s)
def terminal (j : Fin D.val) := a.code 0 (fr.belt.p j.val)

theorem origin (x : Root D) :
    a.flow.src 0 x = a.pole x.1 ∧ a.flow.dst 0 x = a.terminal x.2 :=
  ⟨congrArg (a.code 0) (fr.center _ _),congrArg (a.code 0) (fr.spoke _ _)⟩

theorem terminal_inj : Function.Injective a.terminal :=
  fun i j h => Fin.ext (fr.belt.inj _ _ i.isLt j.isLt ((a.code 0).injective h))

theorem separate : Disjoint (Function.support (a.flow.b (mass D true)))
    (Function.support (a.flow.b (mass D false))) :=
  a.disjoint (i := some 1) (j := some 0) (by decide)

theorem zero_product (v : V) :
    a.flow.b (mass D true) v * a.flow.b (mass D false) v = 0 := by
  by_cases h : a.flow.b (mass D true) v = 0
  · rw [h,zero_mul]
  have z : a.flow.b (mass D false) v = 0 :=
    by_contra fun he => Set.disjoint_left.mp a.separate h he
  rw [z,mul_zero]

theorem old (s) (x) : a.flow.b (mass D s) (a.code 0 x) = 0 := by
  by_contra h
  obtain ⟨n,hv,_⟩ := a.served h
  exact (mem_sdiff.mp hv).2 (a.mono (Nat.zero_le n) (a.mem.mpr ⟨_,rfl⟩))

theorem layer_bound (s : Bool) (n) (v) (hv : v ∈ a.G n) :
    a.flow.b (mass D s) v ≤ 0.34/(D.val:ℝ)*0.46^n := by
  by_cases h : a.flow.b (mass D s) v = 0
  · rw [h]; positivity
  obtain ⟨c,hc,_⟩ := a.complete (a.good _) (Nat.zero_le _) hv h
  apply le_trans (single_le_sum (f := a.flow.b (mass D s)) (fun x _ => (a.good _).nonneg x) hc)
  rw [mass,a.group_sum]
  exact group_cap _ _ _

theorem max_bound (s : Bool) (v : V) :
    a.flow.b (mass D s) v ≤ 0.34/(D.val:ℝ) := by
  by_cases h : a.flow.b (mass D s) v = 0
  · rw [h]; positivity
  obtain ⟨n,hv,_⟩ := a.served h
  exact le_trans (a.layer_bound s n v hv) (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)))

theorem total_bound (s : Bool) (S : Finset V) :
    ∑ v ∈ S, (a.flow.b (mass D s) v)^2 ≤ 1.028/(D.val:ℝ) :=
  a.square _ (Cycle.budget D s) S

theorem summable (s : Bool) :
    Summable (fun v => (a.flow.b (mass D s) v)^2) ∧
    (∑' v, (a.flow.b (mass D s) v)^2) ≤ 1.028/(D.val:ℝ) :=
  ⟨summable_of_sum_le (fun _ => sq_nonneg _) (a.total_bound s),
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (a.total_bound s)⟩

end CFMPA.Quant.Physical.Cycle.Frame.Placement
