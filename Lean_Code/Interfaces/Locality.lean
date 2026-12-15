import Lean_Code.Proofs.Volume.Recursion

/-! R2 Proposition vol:all, locality in radius k. The two triangulations
may have different tile types, valence ranges and numbers of edges. Only
the incidence data in the indicated neighbourhood are matched. The
condition retains multiplicities of all six local slots. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical
variable {T U : Type} [Fintype T] [Fintype U]
  (P : Pairing T) (Q : Pairing U) {α : Type}
  (Y : Edge P → α) (Z : Edge Q → α)

/-- A rooted match of labelled incidences out to k steps. At the outer
radius only the value of the edge label is queried. -/
def Match : ℕ → Edge P → Edge Q → Prop
  | 0, e, f => Y e = Z f
  | k+1, e, f => ∃ a : ↥(slots P e) ≃ ↥(slots Q f), ∀ s,
      s.val.2 = (a s).val.2 ∧ ∀ j : Fin 6, Match k
        (read P (s.val.1,j)) (read Q ((a s).val.1,j))

variable {P Q Y Z} {k n : ℕ} {e : Edge P} {f : Edge Q}

theorem Match.pred (h : Match P Q Y Z (k+1) e f) : Match P Q Y Z k e f := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (degree_pos P e)
  let t : ↥(slots P e) := ⟨s,hs⟩
  have E := (ha t).2 t.val.2
  have h₁ : read P (t.val.1,t.val.2) = e := (Finset.mem_filter.mp t.property).2
  have h₂ : read Q ((a t).val.1,t.val.2) = f := by
    rw [(ha t).1]
    exact (Finset.mem_filter.mp (a t).property).2
  rwa [h₁,h₂] at E

theorem Match.shrink (h : Match P Q Y Z k e f) (hn : n ≤ k) : Match P Q Y Z n e f := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih h.pred

theorem Match.value (h : Match P Q Y Z k e f) : Y e = Z f :=
  h.shrink (Nat.zero_le _)

theorem Match.map (h : Match P Q Y Z k e f) {β : Type} (φ : α → β) :
    Match P Q (φ ∘ Y) (φ ∘ Z) k e f := by
  induction k generalizing e f with
  | zero => exact congrArg φ h.value
  | succ k ih =>
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun s => ⟨(ha s).1,fun j => ih ((ha s).2 j)⟩⟩

private theorem mean_match (a : ↥(slots P e) ≃ ↥(slots Q f))
    (v : SlotAt T → ℝ) (u : SlotAt U → ℝ)
    (h : ∀ s, v s.val = u (a s).val) : mean P v e = mean Q u f := by
  have d : degree P e = degree Q f := by
    simpa only [degree,Fintype.card_coe] using Fintype.card_congr a
  rw [mean,mean,d,← Finset.sum_coe_sort,← Finset.sum_coe_sort (slots Q f)]
  exact congrArg (fun x : ℝ => x / degree Q f) (Fintype.sum_equiv a _ _ h)

variable {A : Edge P → ℝ} {B : Edge Q → ℝ}
  (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ)

theorem w_local (h : Match P Q A B k e f) :
    w P ψ A k e = w Q ψ B k f := by
  induction k using Nat.strong_induction_on generalizing e f with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [w_succ,w_succ]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h0,ht⟩ := bucket_lt hi
      unfold term
      rw [ih _ h0 (h.shrink h0.le)]
      obtain ⟨a,ha⟩ := h
      refine congrArg (_ * ·) (mean_match a _ _ ?_)
      intro s
      rw [(ha s).1]
      apply congrArg (ψ _ _)
      funext t j
      have m := (ha s).2 j
      simp only [pull,m.value,ih _ (ht t).1 (m.shrink (Nat.le_of_lt_succ (ht t).1)),
        ih _ (ht t).2 (m.shrink (Nat.le_of_lt_succ (ht t).2))]

theorem w_valences (h : Match P Q (degree P) (degree Q) k e f) :
    w P ψ (fun a => (ell P a)^2) k e = w Q ψ (fun b => (ell Q b)^2) k f :=
  w_local ψ (h.map (fun d => (2*π/(d:ℝ))^2))

/-- The closed k-step neighbourhood in the edge incidence graph. -/
def withinSteps (P : Pairing T) : ℕ → Edge P → Set (Edge P)
  | 0, a => {a}
  | m+1, a => {b | ∃ s ∈ slots P a, ∃ j : Fin 6, b ∈ withinSteps P m (read P (s.1,j))}

theorem match_of_eqOn {A B : Edge P → ℝ}
    (h : Set.EqOn A B (withinSteps P k e)) : Match P P A B k e e := by
  induction k generalizing e with
  | zero => exact h (show e ∈ ({e} : Set (Edge P)) from rfl)
  | succ k ih =>
    exact ⟨Equiv.refl _,fun s => ⟨rfl,fun j => ih (fun b hb => h ⟨s.val,s.property,j,hb⟩)⟩⟩

theorem w_eqOn {A B : Edge P → ℝ} (h : Set.EqOn A B (withinSteps P k e)) :
    w P ψ A k e = w P ψ B k e := w_local ψ (match_of_eqOn h)

end CFMPA.Volume.Series
#print axioms CFMPA.Volume.Series.w_local
#print axioms CFMPA.Volume.Series.w_valences
#print axioms CFMPA.Volume.Series.w_eqOn
