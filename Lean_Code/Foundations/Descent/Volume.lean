import Lean_Code.Foundations.Descent.Chart

/-! R1 §7. Finite three-dimensional Hausdorff covering cost.
Grid centers are chosen in the chart image. This works unchanged at the
boundary and does not require extending the metric past a half-ball. -/

namespace CFMP7.Descent
open CFMP7.Spec Metric

private theorem cosh_bound {d r : ℝ} (hd : 0 ≤ d) (hr : d ≤ r+r) :
    d^2 ≤ (2 * Real.cosh d - 2) * (Real.exp r)^2 := by
  have he := Real.exp_pos d
  have idn : (Real.exp d - 1)^2 = (2 * Real.cosh d - 2) * Real.exp d := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  have pos : 0 ≤ 2 * Real.cosh d - 2 :=
    nonneg_of_mul_nonneg_left (idn ▸ sq_nonneg (Real.exp d - 1)) he
  calc
    d^2 ≤ (Real.exp d - 1)^2 := by nlinarith [Real.add_one_le_exp d]
    _ = _ := idn
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by rw [pow_two, ← Real.exp_add]; exact Real.exp_le_exp.mpr hr) pos

private theorem grid {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 0 < n) :
    ∃ cell : Set.Ioo (-A) A → Fin n, ∀ x y, cell x = cell y →
      ((x : ℝ) - (y : ℝ))^2 < (2*A / n)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let f (x : Set.Ioo (-A) A) := ((x : ℝ) + A) * n / (2 * A)
  have fpos (x) : 0 ≤ f x :=
    div_nonneg (mul_nonneg (by linarith [x.property.1]) hn'.le) (by linarith)
  have flt (x) : f x < n := by
    apply (div_lt_iff₀ (by linarith : 0 < 2 * A)).mpr
    rw [mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right (by linarith [x.property.2]) hn'
  refine ⟨fun x => ⟨⌊f x⌋₊, (Nat.floor_lt (fpos x)).mpr (flt x)⟩, ?_⟩
  have small (x y) (h : ⌊f x⌋₊ = ⌊f y⌋₊) : (x : ℝ) - (y : ℝ) < 2*A/n := by
    have h1 := Nat.lt_floor_add_one (f x)
    rw [h] at h1
    have h2 := Nat.floor_le (fpos y)
    have h3 : f x - f y < 1 := by linarith
    unfold f at h3
    rw [← sub_div, div_lt_iff₀ (by linarith : 0 < 2*A)] at h3
    rw [lt_div_iff₀ hn']
    linarith
  intro x y he
  have eq := congrArg Fin.val he
  exact sq_lt_sq' (by linarith [small y x eq.symm]) (small x y eq)

private theorem spatial {x : V4} {b : Prop} {r : ℝ} (h : x ∈ modelBall b r)
    (i : Fin 3) : x i.succ ∈ Set.Ioo (-Real.cosh r) (Real.cosh r) := by
  have hu := h.1
  unfold lorentz at hu
  have h0 := h.2.1
  have hr := h.2.2.1
  have H (j : Fin 4) (hj : (x j)^2 < (x 0)^2) :
      x j ∈ Set.Ioo (-Real.cosh r) (Real.cosh r) := by
    have ha := sq_lt_sq.mp hj
    rw [abs_of_pos h0] at ha
    exact abs_lt.mp (ha.trans hr)
  apply H
  fin_cases i
  · change (x 1)^2 < (x 0)^2
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  · change (x 2)^2 < (x 0)^2
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
  · change (x 3)^2 < (x 0)^2
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private theorem small_spatial {x y : V4} {d r w : ℝ} (hw : 0 < w)
    (hx : lorentz x x = -1) (hy : lorentz y y = -1)
    (hd : 0 ≤ d) (hr : d ≤ r+r) (he : Real.cosh d = -lorentz x y)
    (hc : ∀ i : Fin 3, (x i.succ - y i.succ)^2 < w^2) :
    d < 2 * w * Real.exp r := by
  have h0 : (x 1 - y 1)^2 < w^2 := hc 0
  have h1 : (x 2 - y 2)^2 < w^2 := hc 1
  have h2 : (x 3 - y 3)^2 < w^2 := hc 2
  have hm : 2 * Real.cosh d - 2 < (2*w)^2 := by
    unfold lorentz at *
    nlinarith [sq_nonneg (x 0 - y 0)]
  have he2 := mul_lt_mul_of_pos_right hm (sq_pos_of_pos (Real.exp_pos r))
  have hs : d^2 < (2*w*Real.exp r)^2 := by
    rw [mul_pow]
    exact (cosh_bound hd hr).trans_lt he2
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hs

variable {X : Type} [MetricSpace X] {bd : Set X}

/-- A single chart has a uniform cubic covering count at arbitrary resolution. -/
theorem chart_cover {c : X} (h : LocalChart bd c) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ n : ℕ, 0 < n →
      ∃ center : (Fin 3 → Fin n) → X, ∀ y ∈ ball c r, ∃ i,
        dist y (center i) < K / n := by
  classical
  obtain ⟨r, φ, hr, _, hbij, _, hd⟩ := h
  have ha : 0 < Real.cosh r := by
    rw [Real.cosh_eq]
    positivity
  refine ⟨r, 4 * Real.cosh r * Real.exp r, hr, by positivity, ?_⟩
  intro n hn
  obtain ⟨cell, hcell⟩ := grid ha hn
  let tag (y : ball c r) (i : Fin 3) :=
    cell ⟨φ y.val i.succ, spatial (hbij.mapsTo y.property) i⟩
  letI : Nonempty (ball c r) := ⟨⟨c, mem_ball_self hr⟩⟩
  refine ⟨fun i => (Function.invFun tag i).val, ?_⟩
  intro y hy
  let u : ball c r := ⟨y,hy⟩
  let v := Function.invFun tag (tag u)
  have htag : tag u = tag v :=
    (Function.invFun_eq (f := tag) (show tag u ∈ Set.range tag from ⟨u, rfl⟩)).symm
  refine ⟨tag u, ?_⟩
  rw [show 4 * Real.cosh r * Real.exp r / n =
    2 * (2 * Real.cosh r / n) * Real.exp r by ring]
  apply small_spatial (by positivity) (hbij.mapsTo hy).1 (hbij.mapsTo v.property).1
    dist_nonneg _ (hd y hy v.val v.property)
  · intro i
    exact hcell _ _ (congrFun htag i)
  · exact (dist_triangle y c v.val).trans (add_le_add (mem_ball.mp hy).le
      ((dist_comm _ _).trans_le (mem_ball.mp v.property).le))

theorem finite_volume [CompactSpace X] (atlas : ∀ x, LocalChart bd x) : FiniteVolume X := by
  classical
  choose r K hr hK cover using fun x => chart_cover (atlas x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, mem_ball_self (hr x)⟩)
  let A := 1 + ∑ x ∈ s, K x
  have hA : 0 < A := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun x _ => (hK x).le)
  refine ⟨s.card * (2*A)^3, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (A / ε)
  have hn' : 0 < (n : ℝ) := (div_pos hA hε).trans hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  choose center hcenter using fun x => cover x n hn0
  let I := s × (Fin 3 → Fin n)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => center (e.symm i).1 (e.symm i).2,
    fun _ => A/n, fun _ => ⟨div_pos hA hn', (div_lt_iff₀ hn').mpr ?_⟩, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hn
  · intro y
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
    obtain ⟨hxs, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := hcenter x y hy
    refine ⟨e (⟨x,hxs⟩,j), ?_⟩
    simp only [mem_ball, Equiv.symm_apply_apply]
    have hle : K x ≤ A := le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := K) (fun u _ => (hK u).le) hxs)
    exact hj.trans_le (div_le_div_of_nonneg_right hle hn'.le)
  · have hcard : Fintype.card I = s.card * n^3 := by simp [I]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
    push_cast
    apply le_of_eq
    field_simp

end CFMP7.Descent

