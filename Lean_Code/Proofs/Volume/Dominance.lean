import Lean_Code.Proofs.Volume.Expansion

/-! Uniform majorization by nonnegative matrices.  This is an alternative
to weighted Hölder in R2 2230–2258: products use x^i y^j ≤ x^(i+j)+y^(i+j),
losing only a geometric factor in the scalar majorant. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global

variable {A E : Type} [Fintype A] [Fintype E]
def Dom (p : A → ℝ) (q Y : E → ℝ) (k : ℕ) (c : ℝ) (f : A → ℝ) : Prop :=
  0 ≤ c ∧ ∃ M : A → E → ℝ,
  (∀ a e, 0 ≤ M a e) ∧ (∀ a, ∑ e, M a e ≤ c) ∧
  (∀ e, ∑ a, p a * M a e ≤ c * q e) ∧
  (∀ a, |f a| ≤ ∑ e, M a e * Y e ^ k)

variable {p : A → ℝ} {q Y : E → ℝ} {k j : ℕ} {c d : ℝ} {f g : A → ℝ}
theorem Dom.zero : Dom p q Y k 0 (fun _ => 0) := by
  exact ⟨le_rfl,fun _ _ => 0, by simp, by simp, by simp, by simp⟩

theorem Dom.one : Dom q q Y 0 1 (fun _ => 1) := by
  classical
  exact ⟨zero_le_one,fun a e => if a=e then 1 else 0,
    by intros; dsimp; split <;> simp,by simp,by simp,by simp⟩

theorem Dom.input (hY : ∀ e, 0 ≤ Y e) : Dom q q Y 1 1 Y := by
  classical
  exact ⟨zero_le_one,fun a e => if a=e then 1 else 0,
    by intros; dsimp; split <;> simp,by simp,by simp,by simp [abs_of_nonneg (hY _)]⟩

theorem Dom.mono (h : Dom p q Y k c f) (hg : ∀ a, |g a| ≤ |f a|) :
    Dom p q Y k c g := by
  obtain ⟨hc,M,hM,hr,ht,hu⟩ := h
  exact ⟨hc,M,hM,hr,ht,fun a => (hg a).trans (hu a)⟩

theorem Dom.scale (h : Dom p q Y k c f) (hd : 0 ≤ d) :
    Dom p q Y k (d*c) (fun a => d * f a) := by
  obtain ⟨hc,M,hM,hr,ht,hu⟩ := h
  refine ⟨mul_nonneg hd hc,fun a e => d*M a e,fun a e => mul_nonneg hd (hM a e),?_,?_,?_⟩
  · intro a
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hr a) hd
  · intro e
    simp_rw [mul_left_comm (p _) d,← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht e) hd
  · intro a
    simp_rw [abs_mul,abs_of_nonneg hd,mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hu a) hd

theorem Dom.add (h : Dom p q Y k c f) (h' : Dom p q Y k d g) :
    Dom p q Y k (c+d) (fun a => f a + g a) := by
  obtain ⟨hc,M,hM,hr,ht,hu⟩ := h
  obtain ⟨hd,N,hN,hr',ht',hu'⟩ := h'
  refine ⟨add_nonneg hc hd,fun a e => M a e + N a e,fun a e => add_nonneg (hM a e) (hN a e),?_,?_,?_⟩
  · intro a
    rw [Finset.sum_add_distrib]
    exact add_le_add (hr a) (hr' a)
  · intro e
    simp_rw [mul_add,Finset.sum_add_distrib,add_mul]
    exact add_le_add (ht e) (ht' e)
  · intro a
    simp_rw [add_mul,Finset.sum_add_distrib]
    exact (abs_add_le _ _).trans (add_le_add (hu a) (hu' a))

theorem Dom.sum {I : Type} (s : Finset I) (b : I → ℝ) (w : I → A → ℝ)
    (h : ∀ i ∈ s, Dom p q Y k (b i) (w i)) :
    Dom p q Y k (∑ i ∈ s, b i) (fun a => ∑ i ∈ s, w i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Dom.zero (p:=p) (q:=q) (Y:=Y) (k:=k))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun l hl => h l (by simp [hl]))

theorem Dom.sup (h : Dom p q Y k c f) (hY : ∀ e, 0 ≤ Y e)
    {r : ℝ} (hr : 0 ≤ r) (hy : ∀ e, Y e ≤ r) (a : A) : |f a| ≤ c * r^k := by
  obtain ⟨hc,M,hM,hrow,ht,hu⟩ := h
  refine (hu a).trans ((Finset.sum_le_sum (s:=Finset.univ)
    (fun e _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hY e) (hy e) k) (hM a e))).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hrow a) (pow_nonneg hr k)

private theorem pair_prod (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : ℕ) :
    x^i * y^j ≤ x^(i+j) + y^(i+j) := by
  rw [pow_add,pow_add]
  cases le_total x y with
  | inl h =>
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h i) (pow_nonneg hy j)).trans
      (le_add_of_nonneg_left (by positivity))
  | inr h =>
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h j) (pow_nonneg hx i)).trans
      (le_add_of_nonneg_right (by positivity))

theorem Dom.mul (h : Dom p q Y k c f) (h' : Dom p q Y j d g) (hY : ∀ e, 0 ≤ Y e) :
    Dom p q Y (k+j) (2*c*d) (fun a => f a * g a) := by
  obtain ⟨hc,M,hM,hr,ht,hu⟩ := h
  obtain ⟨hd,N,hN,hr',ht',hu'⟩ := h'
  refine ⟨by positivity,fun a e => d*M a e + c*N a e,
    fun a e => add_nonneg (mul_nonneg hd (hM a e)) (mul_nonneg hc (hN a e)),?_,?_,?_⟩
  · intro a
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hr a) hd,mul_le_mul_of_nonneg_left (hr' a) hc]
  · intro e
    simp only [mul_add,mul_left_comm (p _) d,mul_left_comm (p _) c,← Finset.mul_sum,
      Finset.sum_add_distrib]
    linarith only [mul_le_mul_of_nonneg_left (ht e) hd,mul_le_mul_of_nonneg_left (ht' e) hc]
  · intro a
    rw [abs_mul]
    refine (mul_le_mul (hu a) (hu' a) (abs_nonneg _) ((abs_nonneg _).trans (hu a))).trans ?_
    have aux (e : E) :
        (∑ t, M a t * Y t ^ k) * Y e ^ j ≤
          (∑ t, M a t * Y t ^ (k+j)) + c * Y e ^ (k+j) := by
      rw [Finset.sum_mul]
      refine le_trans (b:=(∑ t, M a t * (Y t ^ (k+j) + Y e ^ (k+j)))) ?_ ?_
      · refine Finset.sum_le_sum fun t _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (pair_prod _ _ (hY t) (hY e) k j) (hM a t)
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hr a) (pow_nonneg (hY e) _))
    let S := ∑ t, M a t * Y t ^ (k+j)
    refine le_trans (b:=∑ e, N a e * (S + c * Y e ^ (k+j))) ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (aux e) (hN a e)
    simp only [mul_add,add_mul,Finset.sum_add_distrib,← Finset.sum_mul,mul_assoc,
      mul_left_comm (N a _) c,← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_right (hr' a)
      (Finset.sum_nonneg fun t _ => mul_nonneg (hM a t) (pow_nonneg (hY t) _))) le_rfl

theorem Dom.mass {u : E → ℝ} (h : Dom q q Y k c u) (hq : ∀ e, 0 ≤ q e)
    (hY : ∀ e, 0 ≤ Y e) :
    (∑ e, q e * Y e * |u e|) ≤ 2*c * ∑ e, q e * Y e ^ (k+1) := by
  obtain ⟨hb,M,hM,hr,ht,hu⟩ := h.mul (Dom.input hY) hY
  simp only [mul_one] at ht
  simp only [Finset.mul_sum]
  have h1 (e : E) : q e * Y e * |u e| ≤ ∑ t, q e * M e t * Y t ^ (k+1) := by
    have hu' := hu e
    rw [abs_mul,abs_of_nonneg (hY _)] at hu'
    simp only [mul_assoc,← Finset.mul_sum]
    rw [mul_comm (Y e)]
    exact mul_le_mul_of_nonneg_left hu' (hq e)
  refine (Finset.sum_le_sum (s:=Finset.univ) fun e _ => h1 e).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht t) (pow_nonneg (hY t) _)

end CFMPA.Volume.Series
