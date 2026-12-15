import Lean_Code.Foundations.Annulus.Certificate
import Lean_Code.Foundations.Flow.Basic

/-! R1 §4. Projection through the actual list of occurrences on each branch.
The base labels distinguish the two groups of five chosen disks and four
waists. A boundary waist may carry no branch and then has zero gap. -/
namespace CFMP7.Annulus
open Real Finset
noncomputable section

abbrev Tag := Sum (Fin 5) (Sum (Fin 5) (Fin 4))
def base (active : Fin 4 → Bool) : Tag → ℝ
  | .inl _ => 3/4
  | .inr (.inl _) => 3/5
  | .inr (.inr k) => if active k then 1/8 else 0
def required (H a b : ℝ) (gap : Fin 4 → ℝ) (l : ℝ) : Tag → ℝ
  | .inl _ => H
  | .inr (.inl _) => l - alpha a - alpha b
  | .inr (.inr k) => gap k
def initial (X Y : Fin 5 → ℝ) : Tag → ℝ
  | .inl j => X j
  | .inr (.inl j) => 2 * alpha (Y j)
  | .inr (.inr _) => 0

variable {ι σ : Type} [DecidableEq ι] [Fintype σ] {I : Finset ι}
    {d : ι → ℝ} {X Y : Fin 5 → ℝ} {H a b : ℝ}
    {gap : Fin 4 → ℝ} {active : Fin 4 → Bool} {tag : σ → Tag}
    {w L : σ → ℝ} {mid : σ → List ι}

theorem branch_sum
    (hm : ∀ t, (∑ p, if tag p = t then w p else 0) = base active t)
    (test : Tag → ℝ) : ∑ p, w p * test (tag p) = ∑ t, base active t * test t := by
  simp_rw [← hm, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun t p => (if tag p = t then w p else 0) * test t)]
  simp [ite_mul]

theorem occurrence_sum (I : Finset ι) (d : ι → ℝ) (w : σ → ℝ) (mid : σ → List ι) :
    ∑ p, w p * (∑ i ∈ I, ((mid p).count i : ℝ) * d i) =
    ∑ i ∈ I, Flow.through mid w i * d i := by
  simp only [Flow.through, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem through_nonneg (hw : ∀ p, 0 ≤ w p) (mid : σ → List ι) (i : ι) :
    0 ≤ Flow.through mid w i :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (Nat.cast_nonneg _)

theorem weighted_projection {ε : ℝ}
    (hw : ∀ p, 0 ≤ w p)
    (hm : ∀ t, (∑ p, if tag p = t then w p else 0) = base active t)
    (hg : ∑ k, gap k = 2*H-a-b)
    (hz : ∀ k, active k = false → gap k = 0)
    (hs : ∀ p, 0 < w p → required H a b gap |L p| (tag p) ≤
      initial X Y (tag p) + ∑ i ∈ I, ((mid p).count i : ℝ)*d i)
    (hl : ∀ p, 0 < w p → (∃ j, tag p = .inr (.inl j)) → π-ε ≤ |L p|) :
    projected I d (Flow.through mid w) X Y H a b ε := by
  have hc : ∀ p, w p * required H a b gap (π-ε) (tag p) ≤
      w p * initial X Y (tag p) + w p * (∑ i ∈ I, ((mid p).count i : ℝ)*d i) := by
    intro p
    rw [← mul_add]
    rcases (hw p).eq_or_lt with he|ht
    · simp [← he]
    apply mul_le_mul_of_nonneg_left _ ht.le
    refine le_trans ?_ (hs p ht)
    rcases h : tag p with j | (j|k)
    · exact le_rfl
    · simp only [required]
      linarith [hl p ht ⟨j,h⟩]
    · exact le_rfl
  have wt := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hc p)
  rw [Finset.sum_add_distrib, occurrence_sum, branch_sum hm, branch_sum hm] at wt
  have hk (k : Fin 4) : (if active k then (1:ℝ)/8 else 0) * gap k = 1/8 * gap k := by
    cases h : active k with
    | true => simp
    | false => simp [hz k h]
  simp only [Fintype.sum_sum_type, required, initial, base, hk, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_zero,
    ← Finset.mul_sum, hg] at wt
  unfold projected
  linarith only [wt]

theorem short_path
    (hw : ∀ p, 0 ≤ w p)
    (hm : ∀ t, (∑ p, if tag p = t then w p else 0) = base active t)
    (hg : ∑ k, gap k = 2*H-a-b)
    (hz : ∀ k, active k = false → gap k = 0)
    (hs : ∀ p, 0 < w p → required H a b gap |L p| (tag p) ≤
      initial X Y (tag p) + ∑ i ∈ I, ((mid p).count i : ℝ)*d i)
    (hp : packed I d X Y H a b) (hb : Flow.Budget I (Flow.through mid w)) :
    ∃ p, 0 < w p ∧ (∃ j, tag p = .inr (.inl j)) ∧ |L p| < π-1/200 := by
  by_contra hn
  apply exclude (fun i hi => ⟨through_nonneg hw mid i, hb.2 i hi⟩) hb.1 hp
  apply weighted_projection hw hm hg hz hs
  exact fun p hw' ha => le_of_not_gt fun h => hn ⟨p,hw',ha,h⟩

theorem single_projection
    (hw : ∀ p, 0 ≤ w p) (hm : ∑ p, w p = 1)
    (hs : ∀ p, 0 < w p → H ≤ ∑ i ∈ I, ((mid p).count i : ℝ)*d i) :
    H ≤ ∑ i ∈ I, Flow.through mid w i * d i := by
  have hc : ∀ p, w p * H ≤ w p * (∑ i ∈ I, ((mid p).count i : ℝ)*d i) := by
    intro p
    rcases (hw p).eq_or_lt with he|ht
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (hs p ht) ht.le
  have wt := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hc p)
  rwa [← Finset.sum_mul, hm, one_mul, occurrence_sum] at wt

theorem single_length
    (hw : ∀ p, 0 ≤ w p) (hm : ∑ p, w p = 1)
    (hs : ∀ p, 0 < w p → H ≤ ∑ i ∈ I, ((mid p).count i : ℝ)*d i)
    (hp : ∑ i ∈ I, B (d i) ≤ H) (hb : Flow.SingleBudget I (Flow.through mid w)) :
    H ≤ 532/135 ∧ H < 4 :=
  single_bound (fun i hi => ⟨through_nonneg hw mid i, hb.2 i hi⟩) hb.1.le hp
    (single_projection hw hm hs)

end
end CFMP7.Annulus
