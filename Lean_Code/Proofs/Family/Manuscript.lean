import Lean_Code.Proofs.Family.Genus
import Lean_Code.Proofs.Family.Orientation
import Lean_Code.Proofs.Local.General
import Lean_Code.Proofs.Minimality

/-! R2 Theorem 1.5 (thm:pairs), including the adjoining observations
and the refined multiplicity statement of §12. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Kojima CFMPA.Oct CFMPA.Descent Real Filter Topology
open scoped Classical ArithmeticFunction.Moebius

private theorem scale_limit (x : ℕ → ℝ) (c K : ℝ) (k : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, |x n - c/(n:ℝ)^k| ≤ K/(n:ℝ)^(k+2)) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * x n) atTop (𝓝 c) := by
  have E : Tendsto (fun n : ℕ => K/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h,E.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n hn he hp
  have p : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [Real.dist_eq, show (n:ℝ)^k * x n - c = (n:ℝ)^k * (x n - c/(n:ℝ)^k) by
        field_simp, abs_mul,abs_of_pos (pow_pos p k)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (pow_pos p k).le) ?_
  rw [pow_add,show (n:ℝ)^k * (K / ((n:ℝ)^k * (n:ℝ)^2)) = K/(n:ℝ)^2 by field_simp]
  exact he

theorem V_limits :
    (∀ J : ℕ → ℕ, (∀ᶠ n in atTop, J n < n) →
       Tendsto (fun n : ℕ => (n:ℝ)^4 * (V n (J n+1) - V n (J n))) atTop
         (𝓝 (2*π^4*(1/25-1/169)^2))) ∧
       Tendsto (fun n : ℕ => (n:ℝ)^3 * (V n n - V n 0)) atTop
         (𝓝 (2*π^4*(1/25-1/169)^2)) := by
  obtain ⟨M,K,_,_,h⟩ := V_asymptotic
  have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)
  constructor
  · intro J hJ
    apply scale_limit (fun n => V n (J n+1) - V n (J n)) _ K 4
    filter_upwards [eventually_ge_atTop (2:ℕ),H,hJ] with n hn hm hj
    haveI : NeZero n := ⟨by omega⟩
    have e := (h hn hm).1 _ hj
    rw [div_mul_eq_mul_div] at e
    exact e
  · apply scale_limit (fun n => V n n - V n 0) _ K 3
    filter_upwards [eventually_ge_atTop (2:ℕ),H] with n hn hm
    haveI : NeZero n := ⟨by omega⟩
    have e := (h hn hm).2
    rw [div_mul_eq_mul_div] at e
    exact e

set_option maxHeartbeats 2000000 in
theorem thm_pairs :
    (∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ w : Word n,
      ∃ M : WordSpace w, CompleteSpace M.Space ∧ FiniteVolume M.Space ∧
        ∀ x : M.Space, LocalChart M.bd x) ∧
    (∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ (w : Word n) (M : WordSpace w),
      CompactSpace M.Space ∧ ConnectedSpace M.Space ∧ Orientable (pairing w) ∧
      Geometry (pairing w) M.L ∧ ConnectedSpace ↥M.bd ∧ CompactSpace ↥M.bd ∧
      genus ↥M.bd = 3*n-1 ∧ Nat.card (Germ.Class ↥M.bd) = 2^(2*(3*n-1)) ∧
      (Nat.card (LinkVertex w) : ℤ) - Nat.card (LinkSide w) +
        Nat.card (LinkTriangle n) = 2 - 2 * (3*(n:ℤ)-1) ∧
      Fintype.card (Tet n) = 3*n ∧
      (∃ e : Edge (pairing w) ≃ Bool, degree (pairing w) (e.symm true) = 5*n ∧
        degree (pairing w) (e.symm false) = 13*n) ∧
      (∀ r, counts w r = n * (if r = 1 then 1 else if r = 2 then 2 else 0)) ∧
      (Finset.univ.filter (hasOpp w)).card = 2 * weight w ∧
      Complexity.complexity (pairing w) = 3*n ∧ Kojima.Canonical (pairing w) M.L ∧
      Nonempty (Kojima.Model M.c M.d) ∧ physical (pairing w) M.L = V n (weight w) ∧
      Nonempty ((M.Space ≃ᵢ M.Space) ≃* Multiplicative
        ↥(AddAction.stabilizer (ZMod n) (⟨w,rfl⟩ : Weighted n (weight w)))) ∧
      ∀ (g : M.Space ≃ᵢ M.Space) (o : TopOrient.Orientation M.Space) (t : Tet n)
        (x : TopOrient.Model), x ∈ TopOrient.inside →
        o.sign (g ∘ Oriented.chart M t) x = o.sign (Oriented.chart M t) x) ∧
    (∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ (w v : Word n) (M : WordSpace w) (N : WordSpace v),
      (∀ t, ∃ σ : Equiv.Perm (Fin 6), ∀ i, valence w t i = valence v t (σ i)) ∧
      (weight w = weight v → ∃ σ : Equiv.Perm (Tet n), ∀ t, M.A t = N.A (σ t)) ∧
      (Nonempty (M.Space ≃ₜ N.Space) ↔ ∃ k, Shift w v k) ∧
      (Nonempty (M.Space ≃ᵢ N.Space) ↔ ∃ k, Shift w v k)) ∧
    (∀ {n m : ℕ} [NeZero n] [NeZero m], 2 ≤ n → 2 ≤ m →
      ∀ (w : Word n) (v : Word m) (M : WordSpace w) (N : WordSpace v),
      (M.Space ≃ₜ N.Space) → n = m) ∧
    (∀ {n m j i : ℕ} [NeZero n] [NeZero m], 2 ≤ n → j ≤ n → 2 ≤ m → i ≤ m →
      (V n j = V m i ↔ n = m ∧ j = i)) ∧
    (∀ {n j : ℕ} [NeZero n], 2 ≤ n → j ≤ n →
      ((3*(n:ℝ)-1)*v8 < V n j ∧ V n j < 3*(n:ℝ)*v8) ∧
      (b (V n j) : ℝ) = 1/(n:ℝ) *
        ∑ d ∈ (n.gcd j).divisors, (d.totient : ℝ) * (n/d).choose (j/d) ∧
      ⌈1/(n:ℝ) * n.choose j⌉₊ ≤ b (V n j) ∧
      (∀ r : ℕ, r ∣ n.gcd j → (bOrder (V n j) r : ℝ) = (r:ℝ)/n *
        ∑ d ∈ (n.gcd j/r).divisors, (μ d : ℤ) * ((n/(r*d)).choose (j/(r*d)):ℝ)) ∧
      (n = 2*j+1 → (b (V n j) : ℝ) = (n.choose j : ℝ) / n ∧
        ∀ a : Fiber (V n j), ∀ g : a.val.M.Space ≃ᵢ a.val.M.Space, g = 1)) ∧
    (∀ {n : ℕ} [NeZero n], 2 ≤ n → (2:ℝ)^n / (n*(n+1:ℝ)) ≤ b (V n (n/2))) ∧
    (∀ {n j : ℕ} [NeZero n], 2 ≤ n → j < n →
      0 < V n (j+1) - V n j ∧
      (j+2 ≤ n → V n (j+2) - V n (j+1) < V n (j+1) - V n j)) ∧
    (∃ M K : ℝ, 0 < M ∧ 0 < K ∧ ∀ {N : ℕ} [NeZero N], 2 ≤ N → M ≤ (N:ℝ) →
      (∀ j : ℕ, j < N → |V N (j+1) - V N j -
        2*π^4 / (N:ℝ)^4 * (1/25-1/169)^2| ≤ K / (N:ℝ)^6) ∧
      |V N N - V N 0 - 2*π^4 / (N:ℝ)^3 * (1/25-1/169)^2| ≤ K / (N:ℝ)^5) ∧
    (∀ J : ℕ → ℕ, (∀ᶠ n in atTop, J n < n) →
       Tendsto (fun n : ℕ => (n:ℝ)^4 * (V n (J n+1) - V n (J n))) atTop
         (𝓝 (2*π^4*(1/25-1/169)^2))) ∧
       Tendsto (fun n : ℕ => (n:ℝ)^3 * (V n n - V n 0)) atTop
         (𝓝 (2*π^4*(1/25-1/169)^2)) := by
  refine ⟨fun hn w => geometric_word w hn,?_,?_,?_,?_,?_,?_,?_,V_asymptotic,V_limits⟩
  · intro n _ hn w M
    exact ⟨space_compact M,space_connected M,orientable w,M.geo,boundary_connected M,
      boundary_compact M,boundary_genus M,boundary_count M,link_euler w,tet_card,
      ⟨twoEdges w,degree_eq w true,degree_eq w false⟩,counts_eq w,opposite_count w,
      Complexity.word_minimal w hn,Kojima.word w hn M.geo,
      word_model w hn M.geo M.h M.d M.localPieces, family_volume w M.geo,
      ⟨WordSpace.isometryGroup hn (⟨w,rfl⟩ : Weighted n (weight w)) M⟩,
      Oriented.orientation_preserving M hn⟩
  · intro n _ hn w v M N
    exact ⟨valence_matching w v,fun h => same_shapes h M.geo N.geo M.h N.h,
      M.homeomorphic_iff N hn,M.isometry_iff N hn⟩
  · intro n m _ _ hn hm w v M N
    exact M.homeo_size N hn hm
  · intro n m j i _ _ hn hj hm hi
    exact V_eq_iff hn hj hm hi
  · intro n j _ hn hj
    exact ⟨V_window hn hj,b_formula hn hj,b_lower hn hj,fun _ => b_order_formula hn hj,b_odd hn⟩
  · intro n _ hn
    exact b_central hn
  · intro n j _ hn hj
    exact V_spacing hn hj

end CFMPA.Family
#print axioms CFMPA.Family.thm_pairs
