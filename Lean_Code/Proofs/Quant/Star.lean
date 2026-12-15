import Lean_Code.Proofs.LengthBudget
import Lean_Code.Foundations.Assembly.Sources

/-! R2 §8. An improved estimate from the *actual* finite trace of CFMP7.
No bound on the support size, number of rounds or discarded outlets. -/
noncomputable section
namespace CFMPA.Quant
open CFMP7 CFMP7.Flow CFMP7.Flow.Side CFMP7.Flow.Row Finset Real CFMPA.LengthBudget

private theorem first_value {q : ℝ} (hq : 0 ≤ q) {x : Inlet} (he : x.1 = (two N N,q)) :
    0 ≤ value x ∧ value x ≤ 0.34*q ∧ (4.670 ≤ factor x → value x ≤ 0.34*q / 2) := by
  have hn : 0 ≤ x.1.2 := by rw [he]; exact hq
  have hw : x.1.2 ≤ q := by rw [he]
  have hr : cap x.1.1 ≤ 1.016 := by rw [he]; exact le_rfl
  have hc : 3.054 ≤ factor x := by
    unfold factor
    rw [he]
    generalize x.2 = i
    fin_cases i <;> norm_num [cost,Flow.D,ratio]
  refine ⟨mul_nonneg hn (fraction_nonneg _ _),
    (bound_value (x := x) hn hw hr hc (by norm_num)).trans (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3.054)]; linarith),?_⟩
  intro hf
  have hh : Early x.1.1 := by rw [he]; exact .inl rfl
  exact (bound_value (x := x) hn hw hr ((early_cost hh x.2).2.2 hf) (by norm_num)).trans
    (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6.068)]; linarith)

private theorem first_fan {q : ℝ} (hq : 0 ≤ q) {l : List Inlet} {r : List Edge} {m : ℝ} (f : Fan l r m)
    (h : ∀ x ∈ l, x.1 = (two N N,q)) : m ≤ 0.34*q ∧ ∀ e ∈ r, Controlled (0.34*q) e := by
  cases f with
  | priv x j h' =>
    have h₀ := h x (by simp)
    have a := (first_value hq (x := x) h₀).2.1
    have b := (first_value hq (x := x) h₀).1
    refine ⟨a, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl) <;> exact ⟨b, .inl ⟨a, slow _ _⟩⟩
  | solo x h' | mixed x h' =>
    have h₀ := h x (by simp)
    have a := (first_value hq (x := x) h₀).2.1
    have b := (first_value hq (x := x) h₀).1
    refine ⟨a, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl) <;> exact ⟨b, .inl ⟨a, by norm_num [cap]⟩⟩
  | pair x y i hx hy =>
    have h₁ := h x (by simp)
    have h₂ := h y (by simp)
    have a := (first_value hq (x := x) h₁).1
    have b := (first_value hq (x := y) h₂).1
    have c := (first_value hq (x := x) h₁).2.2 ((D_pos i).2.1.trans hx)
    have d := (first_value hq (x := y) h₂).2.2 ((D_pos i).2.2.trans hy)
    have hsum : value x + value y ≤ 0.34*q := by linarith
    refine ⟨hsum, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl)
    · exact ⟨add_nonneg a b, .inl ⟨hsum, by norm_num [cap]⟩⟩
    · exact ⟨a, .inl ⟨by linarith, by norm_num [cap]⟩⟩
    · exact ⟨b, .inl ⟨by linarith, by norm_num [cap]⟩⟩

variable {V : Type} {μ : V → ℝ} {vs : List V} {d : ℕ}

theorem trace_cost (hd : 5 ≤ d)
    (tr : Trace μ (List.replicate (d*2) (two N N,1/(d:ℝ))) vs) :
    (vs.map fun i => μ i ^ 2).sum ≤ 2*1.016/(d:ℝ) ∧
    ∀ i ∈ vs, 0 < μ i ∧ μ i ≤ 0.34*(1/(d:ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  constructor
  · have hc : ∀ e ∈ List.replicate (d*2) (two N N,1/(d:ℝ)), Controlled (1/(d:ℝ)) e := by
      intro e he
      rw [(List.mem_replicate.mp he).2]
      exact ⟨by dsimp; positivity,.inl ⟨le_rfl,slow _ _⟩⟩
    refine (tr.bounds hc).1.trans_eq ?_
    rw [List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    norm_num [debit,cap,price]
    field_simp
    ring
  cases tr with
  | stop => simp
  | @step _ next now later r s u hm hf hp hz tail =>
    have ho (i : V) (hi : i ∈ now) : μ i ≤ 0.34*(1/(d:ℝ)) ∧
        ∀ e ∈ s i, Controlled (0.34*(1/(d:ℝ))) e := by
      refine first_fan (by positivity) (hf i hi) ?_
      intro x hx
      have h := hm.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,hx⟩))
      obtain ⟨e,he,hj⟩ := List.mem_flatMap.mp h
      simp [outlets] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> exact (List.mem_replicate.mp he).2
    have hc : ∀ e ∈ next, Controlled (0.34*(1/(d:ℝ))) e := by
      intro e he
      obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp (hz.subset he)
      exact (ho i hi).2 e he
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact ⟨hp i h,(ho i h).1⟩
    exact (tail.bounds hc).2 i h

variable [DecidableEq V] {start : Finset V} {H : ℝ}

theorem star_estimate (hd : 7 ≤ d) (hs : start.card = d) (hw : ∀ i ∈ start, μ i = 1/(d:ℝ))
    (tr : Trace μ (List.replicate (d*2) (two N N,1/(d:ℝ))) vs)
    (hn : vs.Nodup) (hj : Disjoint start vs.toFinset) (w : V → ℝ)
    (hr : H ≤ ∑ i ∈ start ∪ vs.toFinset, μ i * w i)
    (ha : (∑ i ∈ start ∪ vs.toFinset, Annulus.B (w i)) ≤ H) :
    d*H < 25.1 := by
  obtain ⟨hcost,hbound⟩ := trace_cost (by omega : 5 ≤ d) tr
  have hd' : (7:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num) hd'
  have one (t : ℝ) (ht : t < 1) (s : Finset V) (hc : ∀ i ∈ s, 0 ≤ μ i ∧ 4 * μ i ≤ t) :
      2 * (∑ i ∈ s, μ i * w i) ≤ (∑ i ∈ s, Annulus.B (w i)) + 8*LengthBudget.C t*(∑ i ∈ s, μ i^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h := radial_one (w i/2) (hc i hi).1 (hc i hi).2 ht
    change _ ≤ charge (w i/2) + _
    linarith only [h]
  have h1 := one (4/7) (by norm_num) start (by
    intro i hi
    rw [hw i hi]
    exact ⟨by positivity,by linarith⟩)
  have h2 := one (34/175) (by norm_num) vs.toFinset (by
    intro i hi
    obtain ⟨hl,hu⟩ := hbound i (List.mem_toFinset.mp hi)
    exact ⟨hl.le, by linarith⟩)
  have he : ∑ i ∈ start, μ i ^ 2 = 1/(d:ℝ) := by
    calc
      _ = ∑ _i ∈ start, (1/(d:ℝ))^2 := Finset.sum_congr rfl fun i hi => by rw [hw i hi]
      _ = _ := by rw [sum_const,nsmul_eq_mul,hs]; field_simp
  rw [sum_union hj] at ha hr
  rw [he] at h1
  rw [List.sum_toFinset (fun i => μ i ^ 2) hn] at h2
  have hu : H ≤ 8*LengthBudget.C (4/7)*(1/(d:ℝ)) + 8*LengthBudget.C (34/175)*(2*1.016/(d:ℝ)) := by
    linarith only [h1,h2,ha,hr,mul_le_mul_of_nonneg_left hcost
      (by norm_num [LengthBudget.C] : 0 ≤ 8*LengthBudget.C (34/175))]
  norm_num [LengthBudget.C] at hu
  field_simp at hu
  linarith

theorem single_upper {D : Ball.Complex V} {p : V → Ball.V3} {x y : V}
    (h : Ball.Single D p x y) :
    ∃ H, 0 ≤ H ∧ cosh H = Ball.X p x y ∧ 7*H < 25.1 := by
  obtain ⟨H,_,_,_,_,_,w,hh,hx,hw,hm,hs,hi,tr,hn,hd,_,_,ho,hp⟩ := h
  refine ⟨H,hh,hx,?_⟩
  exact_mod_cast star_estimate (d := 7) le_rfl hs hi tr hn hd w
    (Annulus.single_projection hw hm ho) hp

end CFMPA.Quant
