import Lean_Code.Foundations.Flow.Tariff

/-! A private point has two successor spokes. On each side the M/S
    assignment is made jointly, including the case of a zero partner
    on a waist. Freezing removes entries from the outgoing list. -/
namespace CFMP7.Flow
open Side Row
noncomputable section

inductive Attach | left | right | neither

def ends : Attach → Side × Side
  | .left => (M, S)
  | .right => (S, M)
  | .neither => (S, S)

inductive Joint
  | j2 (a : Attach) | j2solo
  | j3 (a b : Attach) | j3single (a : Attach)

def sides : Joint → (Side × Side) × (Side × Side)
  | .j2 a => ((N,N), ends a)
  | .j2solo => ((N,N), (S,S))
  | .j3 a b => (ends a, ends b)
  | .j3single a => ((S,S), ends a)

def privateCost : Joint → ℝ
  | .j2 _ => 3.054
  | .j2solo => 2.944
  | .j3 .. => 3.089
  | .j3single _ => 2.963

def firstRow (j : Joint) := two (sides j).1.1 (sides j).2.1
def secondRow (j : Joint) := two (sides j).1.2 (sides j).2.2

theorem private_joint (j : Joint) :
    1 + cap (firstRow j) + cap (secondRow j) ≤ privateCost j := by
  cases j with
  | j2 a | j3single a => cases a <;>
      norm_num [firstRow, secondRow, privateCost, sides, ends, cap, price]
  | j3 a b => cases a <;> cases b <;>
      norm_num [firstRow, secondRow, privateCost, sides, ends, cap, price]
  | j2solo => norm_num [firstRow, secondRow, privateCost, sides, cap, price]

abbrev Edge := Row × ℝ
abbrev Inlet := Edge × Fin 4

def debit (e : Edge) : ℝ := cap e.1 * e.2^2
def value (x : Inlet) : ℝ := x.1.2 * fraction x.1.1 x.2
def factor (x : Inlet) : ℝ := cost x.1.1 x.2
def payment (x : Inlet) : ℝ := factor x * value x ^ 2

def Early (t : Row) : Prop := t = two N N ∨ t = nearPrivate ∨ t = nearFrozen
def Controlled (T : ℝ) (e : Edge) : Prop :=
  0 ≤ e.2 ∧ ((e.2 ≤ T ∧ cap e.1 ≤ 1.408) ∨
    (T = 0.26 ∧ e.2 ≤ 0.75 ∧ Early e.1) ∨
    (T = 0.26 ∧ e.2 ≤ 1/8 ∧ e.1 = waist))

theorem debit_nonneg (e : Edge) : 0 ≤ debit e :=
  mul_nonneg ((rate_bounds e.1).1.le.trans (rate_bounds e.1).2) (sq_nonneg _)

theorem payment_nonneg (x : Inlet) : 0 ≤ payment x :=
  mul_nonneg (cost_nonneg _ _) (sq_nonneg _)

theorem early_cost {t : Row} (h : Early t) (i : Fin 4) :
    cap t ≤ 1.016 ∧ 2.944 ≤ cost t i ∧ (4.670 ≤ cost t i → 6.068 ≤ cost t i) := by
  rcases h with rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [cap, cost, D, price, ratio]

theorem value_nonneg {T : ℝ} {x : Inlet} (h : Controlled T x.1) : 0 ≤ value x :=
  mul_nonneg h.1 (fraction_nonneg _ _)

theorem value_amount {x : Inlet} (h : 0 ≤ x.1.2) : value x ≤ x.1.2 :=
  mul_le_of_le_one_right h (fraction_le_one _ _)

theorem bound_value {x : Inlet} {A B C : ℝ} (h : 0 ≤ x.1.2)
    (hw : x.1.2 ≤ A) (hr : cap x.1.1 ≤ B) (hc : C ≤ factor x) (hC : 0 < C) :
    value x ≤ A * B / C := by

  unfold value fraction
  rw [← mul_assoc, ← div_eq_mul_inv]
  exact div_le_div₀
    (mul_nonneg (h.trans hw) ((rate_bounds _).1.le.trans ((rate_bounds _).2.trans hr)))
    (mul_le_mul hw ((rate_bounds _).2.trans hr) (rate_bounds _).1.le (h.trans hw)) hC hc

theorem value_bound {T : ℝ} {x : Inlet} (h : Controlled T x.1) : value x ≤ T := by
  rcases h with ⟨hn, ⟨hw,_⟩ | ⟨rfl,hw,he⟩ | ⟨rfl,hw,_⟩⟩
  · exact (value_amount hn).trans hw
  · obtain ⟨h1,h2,_⟩ := early_cost he x.2
    exact (bound_value (x := x) hn hw h1 h2 (by norm_num)).trans (by norm_num)
  · exact (value_amount hn).trans (hw.trans (by norm_num))

theorem half_bound {T : ℝ} {x : Inlet} (h : Controlled T x.1)
    (hf : 4.670 ≤ factor x) : value x ≤ T / 2 := by
  rcases h with ⟨hn, ⟨hw,hc⟩ | ⟨rfl,hw,he⟩ | ⟨rfl,hw,_⟩⟩
  · refine (bound_value (x := x) hn hw hc hf (by norm_num)).trans ?_
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4.670)).mpr
    linarith [hn.trans hw]
  · obtain ⟨h1,_,h2⟩ := early_cost he x.2
    exact (bound_value (x := x) hn hw h1 (h2 hf) (by norm_num)).trans (by norm_num)
  · exact (value_amount hn).trans (hw.trans (by norm_num))

/-- Canonical local incidences before deleting frozen or zero-flow edges. -/
inductive Fan : List Inlet → List Edge → ℝ → Prop
  | priv (x : Inlet) (j : Joint) (h : privateCost j ≤ factor x) :
      Fan [x] [(firstRow j, value x), (secondRow j, value x)] (value x)
  | solo (x : Inlet) (h : 3.816 ≤ factor x) :
      Fan [x] [(single, value x), (single, value x)] (value x)
  | mixed (x : Inlet) (h : 3.738 ≤ factor x) :
      Fan [x] [(merge, value x), (single, value x)] (value x)
  | pair (x y : Inlet) (i : Side)
      (hx : D (ratio i) ≤ factor x) (hy : D (ratio i)⁻¹ ≤ factor y) :
      Fan [x,y] [(merge, value x + value y), (single, value x), (single, value y)]
        (value x + value y)

theorem Fan.estimate {l : List Inlet} {r : List Edge} {m : ℝ} (f : Fan l r m) :
    m^2 + (r.map debit).sum ≤ (l.map payment).sum := by
  cases f with
  | priv x j h =>
    simp [debit, payment]
    linarith [mul_le_mul_of_nonneg_right ((private_joint j).trans h) (sq_nonneg (value x))]
  | solo x h | mixed x h =>
    simp [debit, payment, cap]
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (value x))]
  | pair x y i hx hy =>
    simp [debit, payment, cap]
    linarith [shared_face i (value x) (value y),
      mul_le_mul_of_nonneg_right hx (sq_nonneg (value x)),
      mul_le_mul_of_nonneg_right hy (sq_nonneg (value y))]

theorem slow (a b : Side) : cap (two a b) ≤ 1.408 := by
  cases a <;> cases b <;> norm_num [cap, price]

theorem Fan.control {l : List Inlet} {r : List Edge} {m T : ℝ} (f : Fan l r m)
    (h : ∀ x ∈ l, Controlled T x.1) : m ≤ T ∧ ∀ e ∈ r, Controlled T e := by
  cases f with
  | priv x j h' =>
    have h₀ := h x (by simp)
    have a := value_bound (x := x) h₀
    have b := value_nonneg (x := x) h₀
    refine ⟨a, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl) <;> exact ⟨b, .inl ⟨a, slow _ _⟩⟩
  | solo x h' | mixed x h' =>
    have h₀ := h x (by simp)
    have a := value_bound (x := x) h₀
    have b := value_nonneg (x := x) h₀
    refine ⟨a, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl) <;> exact ⟨b, .inl ⟨a, by norm_num [cap]⟩⟩
  | pair x y i hx hy =>
    have h₁ := h x (by simp)
    have h₂ := h y (by simp)
    have a := value_nonneg (x := x) h₁
    have b := value_nonneg (x := y) h₂
    have c := half_bound (x := x) h₁ ((D_pos i).2.1.trans hx)
    have d := half_bound (x := y) h₂ ((D_pos i).2.2.trans hy)
    have hsum : value x + value y ≤ T := by linarith
    refine ⟨hsum, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl)
    · exact ⟨add_nonneg a b, .inl ⟨hsum, by norm_num [cap]⟩⟩
    · exact ⟨a, .inl ⟨by linarith, by norm_num [cap]⟩⟩
    · exact ⟨b, .inl ⟨by linarith, by norm_num [cap]⟩⟩

end
end CFMP7.Flow
