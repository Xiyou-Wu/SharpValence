import Lean_Code.Foundations.Flow.Trace

/-! Initial tariffs and the two final estimates. Each terminal spoke
    may independently face a private-only waist or a frozen one. Unused
    initial edges may be left in the initial list without spending. -/
namespace CFMP7.Flow
open Side Row
noncomputable section

def near (b : Bool) : Row := if b then nearPrivate else nearFrozen

def spoke (v : ℝ) (b : Fin 4 → Bool) : List Edge :=
  [(near (b 0),v),(near (b 1),v),(near (b 2),v),(near (b 3),v)] ++
    List.replicate 6 (two N N,v)

def doubleSeed (b c : Fin 4 → Bool) : List Edge :=
  spoke (3/4) b ++ spoke (3/5) c ++ List.replicate 4 (waist,1/8)

def singleSeed : List Edge := List.replicate 14 (two N N,1/7)

theorem near_cap (b : Bool) : cap (near b) = 0.921 := by cases b <;> rfl
theorem near_early (b : Bool) : Early (near b) := by cases b <;> simp [near, Early]

theorem spoke_cost (v : ℝ) (b : Fin 4 → Bool) :
    ((spoke v b).map debit).sum = 9.780 * v^2 := by
  have hd (t : Bool) : debit (near t,v) = 0.921 * v^2 := by simp [debit, near_cap]
  have hn : debit (two N N,v) = 1.016 * v^2 := rfl
  simp [spoke, List.replicate_succ, hd, hn]
  <;> ring

theorem double_cost (b c : Fin 4 → Bool) : ((doubleSeed b c).map debit).sum =
    9.780 * ((3/4:ℝ)^2 + (3/5:ℝ)^2) + 4 * 3.089 * (1/8:ℝ)^2 := by
  simp only [doubleSeed, List.map_append, List.sum_append, spoke_cost]
  norm_num [List.replicate_succ, debit, cap]

theorem spoke_control {v : ℝ} (h : 0 ≤ v) (hv : v ≤ 0.75) (b : Fin 4 → Bool) :
    ∀ e ∈ spoke v b, Controlled 0.26 e := by
  have hn (t : Bool) : Controlled 0.26 (near t,v) :=
    ⟨h, .inr (.inl ⟨rfl, hv, near_early t⟩)⟩
  have ho : Controlled 0.26 (two N N,v) :=
    ⟨h, .inr (.inl ⟨rfl, hv, .inl rfl⟩)⟩
  simp [spoke, List.replicate_succ, hn, ho]

theorem double_control (b c : Fin 4 → Bool) :
    ∀ e ∈ doubleSeed b c, Controlled 0.26 e := by
  have hw : Controlled 0.26 (waist,1/8) :=
    ⟨by norm_num, .inr (.inr ⟨rfl, le_rfl, rfl⟩)⟩
  intro e he
  simp only [doubleSeed, List.mem_append] at he
  rcases he with (he | he) | he
  · exact spoke_control (by norm_num) (by norm_num) b _ he
  · exact spoke_control (by norm_num) (by norm_num) c _ he
  · have := (List.mem_replicate.mp he).2
    exact this.symm ▸ hw

variable {α : Type} [DecidableEq α] {μ : α → ℝ} {vs : List α}

theorem budget_of_trace {b c : Fin 4 → Bool}
    (tr : Trace μ (doubleSeed b c) vs) (hn : vs.Nodup) : Budget vs.toFinset μ := by
  obtain ⟨ha,hb⟩ := tr.bounds (double_control b c)
  exact ⟨by rw [List.sum_toFinset _ hn]; exact ha.trans_eq (double_cost b c),
    fun i hi => (hb i (List.mem_toFinset.mp hi)).2⟩

theorem single_control : ∀ e ∈ singleSeed, Controlled (1/7) e := by
  intro e he
  rw [(List.mem_replicate.mp he).2]
  exact ⟨by norm_num, .inl ⟨le_rfl, slow _ _⟩⟩

theorem single_cost : (singleSeed.map debit).sum = 14 * 1.016 * (1/7:ℝ)^2 := by
  norm_num [singleSeed, List.replicate_succ, debit, cap, price]

theorem single_of_trace {start : Finset α} (hs : start.card = 7)
    (hw : ∀ i ∈ start, μ i = 1/7) (tr : Trace μ singleSeed vs)
    (hn : vs.Nodup) (hd : Disjoint start vs.toFinset) :
    SingleBudget (start ∪ vs.toFinset) μ := by
  obtain ⟨ha,hb⟩ := tr.bounds single_control
  have he : ∑ i ∈ start, μ i ^ 2 = 7 * (1/7:ℝ)^2 := by
    calc
      _ = ∑ _i ∈ start, (1/7:ℝ)^2 := Finset.sum_congr rfl fun i hi => by rw [hw i hi]
      _ = _ := by simp [hs]
  constructor
  · rw [Finset.sum_union hd, he, List.sum_toFinset _ hn]
    rw [single_cost] at ha
    linarith
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (hw i hi).le
    · exact (hb i (List.mem_toFinset.mp hi)).2

/-- No insertions, including a bare seven-valent double star. -/
theorem budget_empty (μ : α → ℝ) : Budget ∅ μ :=
  budget_of_trace (Trace.stop (doubleSeed (fun _ => false) (fun _ => false))) List.nodup_nil

end
end CFMP7.Flow
