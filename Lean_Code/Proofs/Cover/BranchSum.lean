import Lean_Code.Proofs.Cover.Branches

/-! R2 §8, lines 1875–1885. The common vertex coding makes the
sum of all branch estimates a single pairing with the disk widths. -/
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


private theorem next_sum (u : W → ℝ) :
    ∑ i : Fin d, u (a.code 0 (r.p (nxt d i.val))) =
    ∑ i : Fin d, u (a.code 0 (r.p i.val)) := by
  let f (i : Fin d) : Fin d := ⟨_,Belt.next_bound i⟩
  have hf : Function.Injective f := by
    intro i j h
    have e : nxt d i.val = nxt d j.val := congrArg Fin.val h
    apply Fin.ext
    unfold nxt at e;split_ifs at e <;> omega
  exact (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)).sum_comp
    (fun i => u (a.code 0 (r.p i.val)))

theorem angle_pairing (u : W → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hs : Summable (fun i => (u i)^2)) :
    ∑' v, a.totalMass c v * u v = (∑ i : Fin d, u (a.code 0 (r.p i.val))) +
      ∑ i, ∑' v, a.angular (c.start i) v * u v := by
  let f (i : Fin d) (v : W) := a.angular (c.start i) v * u v
  have hf (i : Fin d) (_ : i ∈ univ) : Summable (f i) := by
    apply summable_of_sum_le (c := (Astar + ∑' v, (u v)^2)/2)
      (fun v => mul_nonneg (((a.reseed (c.start i)).good none).nonneg v) (hu v))
    intro s
    rw [le_div_iff₀ (by norm_num),mul_comm,mul_sum]
    have bound : ∑ v ∈ s, (a.angular (c.start i) v)^2 ≤ Astar :=
      (a.reseed (c.start i)).square none angular_budget _
    apply le_trans _ (add_le_add bound (hs.sum_le_tsum s (fun _ _ => sq_nonneg _)))
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    change 2 * (a.angular (c.start i) v * u v) ≤ _
    nlinarith only [sq_nonneg (a.angular (c.start i) v - u v)]
  have he (v) (hv : v ∉ a.beltSet r) : (if v ∈ a.beltSet r then (1:ℝ) else 0)*u v = 0 := by
    simp [hv]
  simp_rw [totalMass,add_mul,unionMass,sum_mul]
  rw [Summable.tsum_add (summable_of_ne_finset_zero he) (summable_sum hf),
    tsum_eq_sum he,Summable.tsum_finsetSum hf]
  congr 1
  calc
    _ = ∑ v ∈ a.beltSet r, u v := sum_congr rfl fun v hv => by rw [if_pos hv,one_mul]
    _ = _ := sum_map _ _ _

theorem sufficient (u : W → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hs : Summable (fun i => (u i)^2)) (θ : Fin d → ℝ)
    (turns : 2*π ≤ ∑ i, θ i)
    (h : ∀ i, θ i ≤ u (a.code 0 (r.p (nxt d i.val))) + u (a.code 0 (r.p i.val)) +
      2 * ∑' v, a.angular (c.start i) v * u v) :
    π ≤ ∑' v, a.totalMass c v * u v := by
  have H := turns.trans (sum_le_sum (fun i _ => h i))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,a.next_sum (r := r)] at H
  rw [a.angle_pairing c u hu hs]
  linarith only [H]

end Address
end CFMPA.Quant.Physical.Tower

