import Lean_Code.Proofs.Cover.Buckets

/-! R2 Proposition 5.1. All estimates at once on an actual tower.
The convention here is G n = vertices born on the passage n → n+1. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}

open Filter
open scoped Topology
namespace Address
variable (a : Address w V)

theorem colored_sum (s v) :
    a.flow.after 1 (tint s) v = ∑ i, ∑ k, a.flow.after 1 (dye s i k) v := by
  unfold Flow.after Flow.b Flow.atLayer
  split
  · simp
  split
  · conv_rhs => arg 2;ext;rw [sum_comm]
    rw [sum_comm (s := (univ : Finset (Fin 4)))]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp [tint_eq]
  simp

theorem bucket_tint (s n c) :
    ∑ v ∈ a.bucket s (n+1) c, a.flow.after 1 (tint s) v =
      group (n+1) (tint s (n+2)) c := by
  simp_rw [a.colored_sum]
  rw [group_tint,sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => a.bucket_color .. 

theorem cone_budget (s N) :
    (∑ n ∈ range N, ∑ c, (∑ v ∈ a.bucket s n c, a.flow.b (radial s) v)^2) ≤ Rstar := by
  simp_rw [a.bucket_sum]
  exact radial_budget s N

theorem cone_mixed (s N) :
    4 * (∑ n ∈ range N, ∑ c,
      (∑ v ∈ a.bucket s (n+1) c, a.flow.b (radial s) v) *
      (∑ v ∈ a.bucket s (n+1) c, a.flow.after 1 (tint s) v)) ≤ Mstar := by
  simp_rw [a.bucket_sum,a.bucket_tint]
  have h := mixed_budget s (N+1)
  rw [sum_range_succ'] at h
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by norm_num)) h
  exact sum_nonneg fun c _ => mul_nonneg (group_nonneg _ (weight_nonneg _ _) _) (group_nonneg _ (tint_nonneg _ _) _)

theorem cone_cap (s n c) :
    (∑ v ∈ a.bucket s n c, a.flow.b (radial s) v) ≤ 0.060 * 0.46^n := by
  rw [a.bucket_sum]
  exact group_cap (some s.toNat) n c

def ceiling (k : Option ℕ) := if k = none then Astar else Rstar

theorem whole (k) (S : Finset V) : ∑ v ∈ S, (a.flow.b (weight k) v)^2 ≤ ceiling k := by
  match k with
  | none => exact a.square none angular_budget _
  | some 0 => exact a.square _ (radial_budget false) _
  | some 1 => exact a.square _ (radial_budget true) _
  | some (n+2) =>
    have zero (m) (x : X m) : weight (some (n+2)) m x = 0 := by
      induction m with
      | zero =>
        change Root at x
        rcases x with _|⟨b,i⟩
        · simp [weight,root]
        cases b <;> simp [weight,root]
      | succ m ih =>
        change (p m).Ticket at x
        change weight (some (n+2)) m x.parent * _ = 0
        rw [ih,zero_mul]
    have e (v) : a.flow.b (weight (some (n+2))) v = 0 := by
      simp [Flow.b,Flow.atLayer,zero]
    simp [e,ceiling,Rstar];norm_num

structure Splitting : Prop where
  good : ∀ k, a.flow.Good (weight k) 0
  separated : ∀ i j, i ≠ j →
    Disjoint (Function.support (a.flow.b (weight i))) (Function.support (a.flow.b (weight j)))
  cap : ∀ k n v, v ∈ a.G n →
    a.flow.b (weight k) v ≤ (if k = none then 0.212 else 0.060)*0.46^n
  square : ∀ k, Summable (fun v => (a.flow.b (weight k) v)^2) ∧
    (∑' v, (a.flow.b (weight k) v)^2) ≤ ceiling k
  decay : ∀ k, Tendsto (fun n => ∑ v ∈ a.G n, (a.flow.b (weight k) v)^2) atTop (𝓝 0)
  colored : ∀ s, 4*(∑' v, a.flow.b (radial s) v * a.flow.after 1 (tint s) v) ≤ Mstar
  colors : ∀ s v, a.flow.after 1 (tint s) v = ∑ i, ∑ k, a.flow.after 1 (dye s i k) v
  partition : ∀ s n v, (∃! c, v ∈ a.bucket s n c) ↔
    v ∈ a.G n ∧ a.flow.b (radial s) v ≠ 0
  paired : ∀ n c, (a.bucket false n c).Nonempty ↔ (a.bucket true n (swapPos n c)).Nonempty
  match_total : ∀ n c, (∑ v ∈ a.bucket false n c, a.flow.b (radial false) v) =
    ∑ v ∈ a.bucket true n (swapPos n c), a.flow.b (radial true) v
  match_color : ∀ n c i k, (∑ v ∈ a.bucket false (n+1) c, a.flow.after 1 (dye false i k) v) =
    ∑ v ∈ a.bucket true (n+1) (swapPos (n+1) c), a.flow.after 1 (dye true i k) v
  group_cap : ∀ s n c, (∑ v ∈ a.bucket s n c, a.flow.b (radial s) v) ≤ 0.060*0.46^n
  group_square : ∀ s N, (∑ n ∈ range N, ∑ c,
    (∑ v ∈ a.bucket s n c, a.flow.b (radial s) v)^2) ≤ Rstar
  group_color : ∀ s N, 4*(∑ n ∈ range N, ∑ c,
    (∑ v ∈ a.bucket s (n+1) c, a.flow.b (radial s) v) *
    (∑ v ∈ a.bucket s (n+1) c, a.flow.after 1 (tint s) v)) ≤ Mstar

theorem splitting : a.Splitting := by
  refine ⟨a.good,fun _ _ h => a.disjoint h,a.physical_cap,?_,?_,?_,a.colored_sum,
    fun s n _ => a.bucket_cover s n,a.bucket_iff,?_,?_,a.cone_cap,a.cone_budget,a.cone_mixed⟩
  · intro k
    exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) (a.whole k),
      Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (a.whole k)⟩
  · exact fun k => (layer_sums (a.whole k) a.G a.apart).tendsto_atTop_zero
  · intro s
    rw [mul_comm,←le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    refine Real.tsum_le_of_sum_le
      (fun v => mul_nonneg ((a.good _).nonneg v) ((a.good_tint s).after_nonneg v)) ?_
    intro S
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
    exact a.color_budget s S
  · intro n c; rw [a.bucket_sum,a.bucket_sum];exact group_weight_swap n c
  intro n c i k;rw [a.bucket_color,a.bucket_color];exact group_dye_swap false i k (n+1) c

end Address
end CFMPA.Quant.Physical.Tower
