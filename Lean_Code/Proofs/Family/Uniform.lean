import Lean_Code.Proofs.Family.UniformCover

/-! R2 §12. Global coarse Lipschitz bound by subdividing a
hyperbolic segment into equal parts. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima Deck

theorem Deck.coarse {W W' : Type} {n : W → V4} {m : W' → V4}
    (g : wallRegion n → wallRegion m) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y : wallRegion n, hypDist x.val y.val < δ →
      hypDist (g x).val (g y).val < 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : wallRegion n,
      hypDist (g x).val (g y).val ≤ L * (hypDist x.val y.val + 1) := by
  refine ⟨1/δ+1,by linarith [one_div_pos.mpr hδ],?_⟩
  intro x y
  by_cases ne : x.val = y.val
  · have E : x = y := Subtype.ext ne
    subst y
    change dist (loc (g x)) (loc (g x)) ≤ (1/δ+1)*(dist (loc x) (loc x)+1)
    rw [dist_self,dist_self]
    positivity
  obtain ⟨γ,h0,h1,hm,hd⟩ := wall_geodesic x.property y.property ne
  let D := hypDist x.val y.val
  have hp : 0 ≤ D := (hyp_distance _ _).1
  let k := ⌊D/δ⌋₊+1
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  let r := D/k
  have hr : 0 ≤ r := div_nonneg hp hk.le
  have hs : r < δ := by
    apply (div_lt_iff₀ hk).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp ((Nat.floor_lt (div_nonneg hp hδ.le)).mp (Nat.lt_succ_self _))
  have hl : (k:ℝ)*r = D := mul_div_cancel₀ _ hk.ne'
  let a (i : ℕ) := ((min i k:ℕ):ℝ)*r
  have ha (i : ℕ) : a i ∈ Icc 0 D :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hr,
     (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right i k)) hr).trans_eq hl⟩
  let c (i : ℕ) : wallRegion n := ⟨γ (a i),hm _ (ha i)⟩
  have e0 : c 0 = x := Subtype.ext (by change γ (a 0) = _; simp [a,h0])
  have e1 : c k = y := Subtype.ext (by change γ (a k) = _; simp [a,hl,D,h1])
  have step (i : ℕ) (hi : i ∈ Finset.range k) :
      dist (loc (g (c i))) (loc (g (c (i+1)))) ≤ 1 := by
    have H := Finset.mem_range.mp hi
    apply (h (c i) (c (i+1)) _).le
    change hypDist (γ (a i)) (γ (a (i+1))) < _
    rw [hd]
    unfold a
    rw [min_eq_left H.le,min_eq_left (show i+1 ≤ k from H),Nat.cast_add,Nat.cast_one]
    rw [show (i:ℝ)*r - ((i:ℝ)+1)*r = -r by ring,abs_neg,abs_of_nonneg hr]
    exact hs
  have HH := (dist_le_range_sum_dist (fun i => loc (g (c i))) k).trans (Finset.sum_le_sum step)
  rw [e0,e1,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at HH
  refine HH.trans ?_
  change (k:ℝ) ≤ (1/δ+1)*(D+1)
  unfold k
  rw [Nat.cast_add,Nat.cast_one]
  have hi := Nat.floor_le (div_nonneg hp hδ.le)
  linarith [show D/δ = 1/δ*D by ring, one_div_pos.mpr hδ]

theorem uniform_lift {n : ℕ} [NeZero n] {w v : Word n}
    (M : WordSpace w) (N : WordSpace v) (S : Kojima.Model M.c M.d) (T : Kojima.Model N.c N.d)
    (f : Glued M.c ≃ₜ Glued N.c) (g : wallRegion S.n ≃ₜ wallRegion T.n)
    (pg : ∀ a, T.π (g a) = f (S.π a)) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : wallRegion S.n, hypDist x.val y.val < δ →
       hypDist (g x).val (g y).val < ε) ∧
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : wallRegion S.n,
      hypDist (g x).val (g y).val ≤ L * (hypDist x.val y.val + 1) := by
  have H := Deck.uniform S T f g pg
  obtain ⟨δ,hδ,hi⟩ := H 1 one_pos
  exact ⟨H,Deck.coarse g hδ hi⟩

end CFMPA.Family
#print axioms CFMPA.Family.uniform_lift
