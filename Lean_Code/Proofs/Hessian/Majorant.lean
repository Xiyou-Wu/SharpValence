import Lean_Code.Proofs.Volume.Recursion

/-! R2 vol:all. A geometric majorant by direct positive partial sums,
avoiding an implicit function argument for the scalar power series. -/
noncomputable section
namespace CFMPA.Volume.Series
open Finset
open scoped Classical

def cost (K : ℝ) (u : ℕ → ℝ) (i : Ix) :=
  u i.1 * (K^i.2.1 * ∏ t, (u (i.2.2 t).1 * u (i.2.2 t).2))

def b (K : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ∑ i ∈ bucket (k+1), cost K (fun n => if _h : n < k+1 then b K n else 0) i
termination_by n => n

@[simp] theorem b_zero (K : ℝ) : b K 0 = 1 := by rw [b]

theorem b_succ (K : ℝ) (k : ℕ) :
    b K (k+1) = ∑ i ∈ bucket (k+1), cost K (b K) i := by
  rw [b]
  refine sum_congr rfl fun i hi => ?_
  have h := bucket_lt hi
  simp only [cost,dif_pos h.1,dif_pos (h.2 _).1,dif_pos (h.2 _).2]

theorem b_nonneg {K : ℝ} (hK : 0 < K) (n : ℕ) : 0 ≤ b K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [b_succ]
      apply sum_nonneg
      intro i hi
      have ht := bucket_lt hi
      exact mul_nonneg (ih _ ht.1) (mul_nonneg (pow_nonneg hK.le _)
        (prod_nonneg fun t _ => mul_nonneg (ih _ (ht.2 t).1) (ih _ (ht.2 t).2)))

private theorem sum_box (K : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ box n, cost K u i) =
    (∑ i ∈ range n, u i) * ∑ j ∈ Icc 1 n, (K*(∑ i ∈ range n, u i)^2)^j := by
  unfold box cost
  rw [sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← mul_sum,sum_sigma]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [← mul_sum,mul_pow]
  congr 1
  have he : (∑ i ∈ range n, u i)^2 =
      ∑ p ∈ range n ×ˢ range n, u p.1 * u p.2 := by
    rw [_root_.sq,sum_product,sum_mul]
    simp_rw [mul_sum]
  rw [he,sum_pow' _ (fun p : ℕ × ℕ => u p.1 * u p.2) j]

private theorem weighted (K z : ℝ) (u : ℕ → ℝ) (i : Ix) :
    cost K u i * z^grade i = cost (K*z) (fun n => u n * z^n) i := by
  simp only [cost,grade,pow_add,Finset.prod_mul_distrib,mul_pow,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,← Finset.prod_pow_eq_pow_sum]
  ring

private theorem partial_step {K z : ℝ} (hK : 0 < K) (hz : 0 < z) (n : ℕ) :
    (∑ k ∈ range (n+1), b K k * z^k) ≤
      1 + (∑ k ∈ range n, b K k * z^k) *
        ∑ j ∈ Icc 1 n, (K*z*(∑ k ∈ range n, b K k * z^k)^2)^j := by
  let f := cost (K*z) (fun k => b K k * z^k)
  have he (k : ℕ) : b K (k+1) * z^(k+1) = ∑ i ∈ bucket (k+1), f i := by
    rw [b_succ,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simpa only [(mem_bucket.mp hi).2] using weighted K z (b K) i
  have hdis : Set.PairwiseDisjoint (↑(range n) : Set ℕ) (fun k => bucket (k+1)) := by
    intro k _ l _ hkl
    exact disjoint_left.mpr fun i hk hl => hkl (Nat.succ.inj
      ((mem_bucket.mp hk).2.symm.trans (mem_bucket.mp hl).2))
  rw [sum_range_succ',b_zero,pow_zero,one_mul,add_comm]
  apply add_le_add_right
  simp_rw [he]
  rw [← sum_biUnion hdis,← sum_box (K*z) (fun k => b K k*z^k) n]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hi
    exact grade_box (mem_bucket.mp h).1 ((mem_bucket.mp h).2.le.trans (mem_range.mp hk))
  · intro i _ _
    have hb (m) := mul_nonneg (b_nonneg hK m) (pow_nonneg hz.le m)
    exact mul_nonneg (hb _) (mul_nonneg (pow_nonneg (mul_pos hK hz).le _)
      (prod_nonneg fun t _ => mul_nonneg (hb _) (hb _)))

private theorem geometric (n : ℕ) :
    (∑ j ∈ Icc 1 n, (1/4:ℝ)^j) ≤ 1/2 := by
  have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have he := hh.summable.sum_le_tsum (insert 0 (Icc 1 n)) (fun _ _ => by positivity)
  rw [hh.tsum_eq,sum_insert (by simp),pow_zero] at he
  linarith

private theorem partial_bound {K z : ℝ} (hK : 0 < K) (hz : 0 < z) (he : K*z = 1/16)
    (n : ℕ) : (∑ k ∈ range n, b K k * z^k) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := ∑ k ∈ range n, b K k * z^k
    have hs : 0 ≤ S := sum_nonneg fun k _ => mul_nonneg (b_nonneg hK _) (pow_nonneg hz.le _)
    have hm : K*z*S^2 ≤ 1/4 := by
      rw [he]
      linarith [pow_le_pow_left₀ hs ih 2]
    apply (partial_step hK hz n).trans
    have hh : (∑ j ∈ Icc 1 n, (K*z*S^2)^j) ≤ 1/2 :=
      (sum_le_sum (fun j _ => pow_le_pow_left₀ (by positivity) hm j)).trans (geometric n)
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hh hs) (1 : ℝ)).trans (by
      change 1 + S * (1/2) ≤ 2
      linarith)

theorem b_growth {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, 0 ≤ b K k ∧ b K k ≤ C^k := by
  let z := 1/(16*K)
  have hz : 0 < z := by unfold z; positivity
  have he : K*z = 1/16 := by unfold z; field_simp
  refine ⟨2/z, by positivity, fun k => ⟨b_nonneg hK k,?_⟩⟩
  by_cases hk : k = 0
  · subst k; simp
  rw [div_pow,le_div_iff₀ (pow_pos hz _)]
  have hs := single_le_sum (f := fun i => b K i * z^i)
    (fun i _ => mul_nonneg (b_nonneg hK i) (pow_nonneg hz.le i))
    (show k ∈ range (k+1) by simp)
  exact (hs.trans (partial_bound hK hz he (k+1))).trans (le_self_pow₀ (by norm_num) hk)

end CFMPA.Volume.Series
