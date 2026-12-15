import Lean_Code.Proofs.AnnulusFlow

/-! R2 L1368–1410. Finite tests for countable sums. All operations
below preserve the direction of the radial displacement bounds. -/
noncomputable section
namespace CFMPA.Annulus
open CFMPA.Quant Finset Filter Real
open scoped Classical Topology
variable {B : Type} {d f g : B → ℝ} {a b : ℝ}

def Pay (d f : B → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : Finset B in atTop,
    a ≤ 2 * (∑ v ∈ t, f v * d v) + ε

theorem Pay.of_sum (nonneg : ∀ v, 0 ≤ f v * d v)
    (h : a ≤ 2 * ∑' v, f v * d v) : Pay d f a := by
  intro ε he
  by_cases hs : Summable (fun v => f v * d v)
  · have H := hs.hasSum
    have hc := (H.mul_left 2).eventually (lt_mem_nhds (show a-ε < 2 * ∑' v, f v*d v by linarith))
    filter_upwards [hc] with t ht
    rw [mul_sum]
    exact (sub_le_iff_le_add.mp ht.le)
  rw [tsum_eq_zero_of_not_summable hs] at h
  exact Eventually.of_forall fun t => by linarith [sum_nonneg (s := t) fun i _ => nonneg i]

theorem Pay.add (ha : Pay d f a) (hb : Pay d g b) :
    Pay d (fun v => f v + g v) (a+b) := by
  intro ε he
  filter_upwards [ha (ε/2) (by positivity),hb (ε/2) (by positivity)] with t h₁ h₂
  simp only [add_mul,sum_add_distrib]
  linarith

theorem Pay.mul (ha : Pay d f a) {p : ℝ} (hp : 0 ≤ p) :
    Pay d (fun v => p * f v) (p*a) := by
  intro ε he
  rcases hp.eq_or_lt with rfl|hp
  · exact Eventually.of_forall fun _ => by simpa using he.le
  filter_upwards [ha (ε/p) (by positivity)] with t ht
  simp only [mul_assoc,← mul_sum]
  have h := mul_le_mul_of_nonneg_left ht hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at h
  linarith only [h]

theorem Pay.change (ha : Pay d f a) (hf : ∀ v, f v = g v) (h : b ≤ a) : Pay d g b := by
  rw [← funext hf]
  exact fun ε he => (ha ε he).mono fun _ ht => h.trans ht

theorem Pay.total {ι : Type} [Fintype ι] {x : ι → ℝ} {y : ι → B → ℝ}
    (h : ∀ i, Pay d (y i) (x i)) :
    Pay d (fun v => ∑ i, y i v) (∑ i, x i) := by
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => intro ε he; exact Eventually.of_forall fun _ => by simpa using he.le
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem Pay.eventually_zero : Pay d (fun _ => 0) 0 :=
  fun _ he => Eventually.of_forall fun _ => by simpa using he.le

theorem Pay.point (v : B) : Pay d (fun x => (if v = x then (1:ℝ) else 0)/2) (d v) := by
  intro ε he
  filter_upwards [eventually_ge_atTop ({v} : Finset B)] with t ht
  have hv : v ∈ t := ht (mem_singleton_self _)
  simp only [ite_div,zero_div,ite_mul,zero_mul,sum_ite_eq,if_pos hv]
  linarith

theorem Pay.bound (ha : Pay d f a) (h : ∀ t : Finset B, 2 * (∑ v ∈ t, f v * d v) ≤ b) :
    a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨t,ht⟩ := (ha ε he).exists
  exact ht.trans (add_le_add_left (h t) _)

end CFMPA.Annulus
