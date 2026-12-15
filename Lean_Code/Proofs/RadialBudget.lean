import Lean_Code.Proofs.RadialMatch
import Lean_Code.Proofs.Volume.GroupCap
import Lean_Code.Proofs.RadialMass

/-! R2 L1260–1276. Uniform first- and later-generation estimates
at the physical addresses. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover CFMPA.Quant Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q}
variable {a : w.Address V} {F : Annulus.Flow (Fin 7) U (Fin 4) (Support a)}
    (A : Accounts a F)

theorem later_bound (P : Finset Later) (f : ∀ n : ℕ, Position n → ℝ)
    (hf : ∀ n i, 0 ≤ f n i) :
    (∑ p ∈ P, f (p.1+1) p.2) + (∑ i, f 0 i) ≤
      ∑ n ∈ range (P.sup Sigma.fst + 2), ∑ i, f n i := by
  let D := (range (P.sup Sigma.fst + 1)).sigma (fun n => (univ : Finset (Position (n+1))))
  have h : P ⊆ D := fun p hp => mem_sigma.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Sigma.fst) hp)),mem_univ _⟩
  have H := sum_le_sum_of_subset_of_nonneg h (f := fun p : Later => f (p.1+1) p.2)
    (fun p _ _ => hf _ _)
  unfold D at H
  rw [sum_sigma] at H
  rw [sum_range_succ']
  exact add_le_add_left H _

theorem later_cap (p : Later) : ∑ c, shareAt p c ≤ 0.46*0.060 := by
  rw [shareAt_sum,gross]
  refine (group_cap _ _ _).trans ?_
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.46) (by norm_num) (n := p.1)
  simp only [reduceCtorEq,if_false,pow_succ]
  linarith

theorem tint_bound
    (mix : ∀ N, 4*(∑ n ∈ range N, ∑ c, group n (side false (n+1)) c *
      group n (tint false (n+1)) c) ≤ Mstar) (P : Finset Later) :
    4*(∑ p ∈ P, (∑ c, shareAt p c)*(∑ c, shareAt p c*Annulus.Flow.colored c)) ≤ Mstar := by
  let f (n) (c : Position n) := group n (side false (n+1)) c * group n (tint false (n+1)) c
  have hp (n) (c : Position n) : 0 ≤ f n c :=
    mul_nonneg (group_nonneg _ (weight_nonneg _ _) _) (group_nonneg _ (tint_nonneg _ _) _)
  have he (p : Later) : (∑ c, shareAt p c)*(∑ c, shareAt p c*Annulus.Flow.colored c) =
      f (p.1+1) p.2 := by rw [shareAt_sum,shareAt_color]; unfold f; rw [group_tint]; rfl
  simp_rw [he]
  refine le_trans ?_ (mix (P.sup Sigma.fst + 2))
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
    (sum_nonneg (s := univ) (fun i _ => hp 0 i))).trans (later_bound P f hp)) (by norm_num)

include A
theorem Accounts.exact_mass (v : Support a) :
    F.b v = a.flow.b (side true) v.val + a.flow.b (side false) v.val := by
  rw [Annulus.Flow.b,Fintype.sum_bool,A.total,A.total]

theorem Accounts.first_cap (v : Support a) (hv : v ∈ F.level) : F.b v ≤ 0.060 := by
  obtain ⟨s,hs⟩ := v.property
  obtain ⟨c,hc,_⟩ := a.complete (a.good _) (le_refl 0) ((A.first v).mp hv) hs
  have e : F.b v = a.flow.b (side s) v.val := by
    have H := exclusive a hs
    rw [A.exact_mass]
    cases s <;> simp only [Bool.not_true,Bool.not_false] at H <;> simp [H]
  rw [e]
  apply le_trans (single_le_sum (f := a.flow.b (side s)) (fun k _ => (a.good _).nonneg k) hc)
  rw [a.group_sum]
  exact (group_cap _ _ _).trans (by simp)

theorem Accounts.level_bound :
    (∑ v ∈ F.level, F.b v ^2) ≤ 2*(∑ c, group 0 (side false 1) c ^2) := by
  let W := F.level.image Subtype.val
  have hs : W ⊆ a.G 0 := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (A.first _).mp hx
  let f (s : Bool) (v : V) := a.flow.b (side s) v ^ 2
  have h (s) : (∑ v ∈ W, f s v) ≤ ∑ c, group 0 (side s 1) c ^2 := by
    apply (sum_le_sum_of_subset_of_nonneg hs (f := f s) (fun _ _ _ => sq_nonneg _)).trans
    simpa only [f,pow_two] using a.product (a.good (some s.toNat)) (a.good (some s.toNat))
      (le_refl 0) (le_refl 0)
  have he : (∑ v ∈ F.level, F.b v ^2) = (∑ v ∈ W, f false v) + ∑ v ∈ W, f true v := by
    rw [← sum_add_distrib,sum_image Subtype.val_injective.injOn]
    refine sum_congr rfl fun v _ => ?_
    obtain ⟨s,hs⟩ := v.property
    have H := exclusive a hs
    rw [A.exact_mass]
    cases s <;> simp only [Bool.not_true,Bool.not_false] at H <;> simp [f,H]
  have e : (∑ c, group 0 (side false 1) c ^2) = ∑ c, group 0 (side true 1) c ^2 := by
    rw [← Equiv.sum_comp (swapPos 0) (fun c => group 0 (side true 1) c ^2)]
    exact sum_congr rfl fun c _ => congrArg (· ^2) (group_weight_swap 0 c)
  linarith only [he,e,h false,h true]

theorem Accounts.squares
    (rad : ∀ N, (∑ n ∈ range N, ∑ c, group n (side false (n+1)) c ^2) ≤ Rstar)
    (P : Finset Later) :
    (∑ v ∈ F.level, F.b v ^2) + 2*(∑ p ∈ P, (∑ c, shareAt p c)^2) ≤ 2*Rstar := by
  simp_rw [shareAt_sum,gross]
  have h := later_bound P (fun n c => group n (side false (n+1)) c ^2) (fun _ _ => sq_nonneg _)
  linarith only [A.level_bound,h.trans (rad _)]

end CFMPA.Radial
