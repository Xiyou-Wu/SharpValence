import Lean_Code.Proofs.Quant.CyclePartition 
import Lean_Code.Proofs.Hessian.CycleStart

/-! R2 §8. The cyclic pair of radial lists on the actual tower. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle.Frame
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} {D : Size}

namespace Placement
variable {fr : Frame w D} (a : Placement fr V)



theorem exhaust {s : Finset V} {f : a.flow.Mass} :
    ∃ n, ∀ v ∈ s, a.flow.b f v ≠ 0 → v ∈ a.flow.seen n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ : ∃ n, a.flow.b f x ≠ 0 → x ∈ a.G n := by
      by_cases h : ∃ n, x ∈ a.G n
      · exact ⟨_,fun _ => h.choose_spec⟩
      exact ⟨0,fun e => (e (dif_neg h)).elim⟩
    refine ⟨m+n+1,fun v hv he => ?_⟩
    rcases mem_insert.mp hv with rfl|hs
    · exact mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),hn he⟩
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp (hm v hs he)
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by have := mem_range.mp hi;omega),hh⟩

theorem budget {k l : ℕ} {f g : a.flow.Mass} (hf : a.flow.Good f k) (hg : a.flow.Good g l)
    {r : ℕ} (hk : k ≤ r) (hl : l ≤ r) {S : ℝ}
    (h : ∀ N, (∑ n ∈ range N, if r ≤ n then
      ∑ c, group D n (f (n+1)) c * group D n (g (n+1)) c else 0) ≤ S)
    (s : Finset V) :
    ∑ v ∈ s, a.flow.after r f v * a.flow.after r g v ≤ S := by
  obtain ⟨n,hn⟩ := a.exhaust (s := s) (f := f)
  let A (v) := a.flow.after r f v * a.flow.after r g v
  have pos (v) : 0 ≤ A v := by
    unfold A Flow.after
    split
    · simp
    exact mul_nonneg (hf.nonneg _) (hg.nonneg _)
  calc
    _ = ∑ v ∈ s ∩ a.flow.seen n, A v := by
      symm
      refine sum_subset inter_subset_left fun v hv he => ?_
      have e : a.flow.b f v = 0 := by_contra (fun h => he (mem_inter.mpr ⟨hv,hn v hv h⟩))
      simp [A,Flow.after,e]
    _ ≤ ∑ v ∈ a.flow.seen n, A v :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun v _ _ => pos v)
    _ ≤ _ := by
      rw [Flow.seen,sum_biUnion (fun i _ j _ h => a.flow.apart i j h)]
      apply le_trans _ (h n)
      refine sum_le_sum fun m _ => ?_
      split
      next h =>
        refine le_trans (le_of_eq ?_) (a.product hf hg (hk.trans h) (hl.trans h))
        refine sum_congr rfl fun v hv => ?_
        change v ∈ a.flow.G m at hv
        unfold A
        rw [Flow.after_eq h hv,Flow.after_eq h hv]
      next h =>
        exact le_of_eq (sum_eq_zero fun v hv => by
          have hm : v ∈ a.flow.seen r := mem_biUnion.mpr ⟨m,mem_range.mpr (lt_of_not_ge h),hv⟩
          simp [A,Flow.after,hm])

theorem square (k : Option ℕ) {S : ℝ}
    (h : ∀ N, (∑ n ∈ range N, ∑ c, (group D n (weight D k (n+1)) c)^2) ≤ S)
    (s : Finset V) : ∑ v ∈ s, (a.flow.b (weight D k) v)^2 ≤ S := by
  have t := a.budget (a.good k) (a.good k) le_rfl le_rfl (S := S)
    (fun N => by simpa [pow_two] using h N) s
  simpa [Flow.after,Flow.seen,pow_two] using t


end Placement
end CFMPA.Quant.Physical.Cycle.Frame
