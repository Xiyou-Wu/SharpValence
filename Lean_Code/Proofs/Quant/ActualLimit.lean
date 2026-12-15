import Lean_Code.Proofs.Quant.Actual

/-! Pass the angle cap along the very subsequence giving the marked deck
development and hence the realization. -/
noncomputable section
namespace CFMPA.Quant
open CFMP7 CFMP7.Assembly CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Limits CFMP7.Spec Real Filter
open scoped Classical Topology

variable {V T E U Γ : Type}

theorem six_marked (p : V → Ball.V3) (t : Ball.Tet V) (q : Flags.Local) :
    sixAt p t ∘ Slot.perm q = sixAt p (t ∘ Slot.order q) := by
  funext i
  simp only [Function.comp_apply,sixAt]
  rcases Slot.by_vertices q i with h|h
  · rw [h]
  · rw [h]
    exact Ball.X_eq p _ _

theorem six_flip (p : V → Ball.V3) (t : Ball.Tet V) :
    sixAt p t ∘ flipSix = sixAt p (t ∘ Equiv.swap (0 : Fin 4) 1) := by
  funext i
  fin_cases i
  · exact Ball.X_eq p _ _
  all_goals rfl

theorem inLevel_cap {s : Level} {p : s.Rep} {l : E → ℝ} {a : Fin 6 → E}
    (h : InLevel s p (X l ∘ a)) (hp : Capped s.ball p.val) (k : Fin 6) :
    θ l (a ∘ rotate k) ≤ π - 1/200 := by
  obtain ⟨t,ht,he⟩ := h
  let f (z : Fin 6 → ℝ) := Gram.angle (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
  change f ((X l ∘ a) ∘ Slot.perm (Flags.pick k)) ≤ _
  rcases he with he | he
  · rw [he,six_marked]
    exact hp t ht (Slot.order (Flags.pick k)) (Slot.order_bijective (Flags.pick k)).1
  · rw [he,six_flip,six_marked]
    exact hp t ht (Equiv.swap (0 : Fin 4) 1 ∘ Slot.order (Flags.pick k)) ((Equiv.swap (0 : Fin 4) 1).injective.comp (Slot.order_bijective (Flags.pick k)).1)

variable [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}

theorem limit_cap {m : Lifts P U E Γ} (s : m.Exhaustion)
    (p : ∀ n i, (s.level n i).Rep)
    (hc : ∀ n i, Capped (s.level n i).ball (p n i).val)
    {l : E → ℝ} {φ : ℕ → ℕ} (hm : StrictMono φ)
    (ht : Tendsto ((fun n => s.lengths n (p n)) ∘ φ) atTop (𝓝 l))
    {d : Spec.Edge P → ℝ} (hd : ∀ e, d (m.proj e) = l e)
    (v : SlotAt T) : dihedral P (X d) v ≤ π - 1/200 := by
  obtain ⟨t,k⟩ := v
  obtain ⟨u,rfl⟩ := m.blockOnto t
  have he (j) : X d (read P (m.block u,j)) = X l (m.slot u j) := by
    rw [← m.reads]
    exact congrArg Real.cosh (hd _)
  simp only [dihedral,localSix,he]
  change θ l (m.slot u ∘ rotate k) ≤ _
  apply le_of_tendsto ((continuous_θ _).continuousAt.tendsto.comp ht)
  filter_upwards [hm.tendsto_atTop.eventually (s.readout u)] with n hn
  obtain ⟨i,hi⟩ := hn (p (φ n))
  exact inLevel_cap hi (hc _ i) k

variable [Nonempty T]

theorem oriented_capped (seven : Seven P) (orient : Orientable P) :
    ∃ d : Spec.Edge P → ℝ, Closed P (X d) ∧
      (∀ e, 0 < d e ∧ d e ≤ 4) ∧
      ∀ v, dihedral P (X d) v ≤ π - 1/200 := by
  obtain ⟨Q,numbering,compat⟩ := orient
  let rel : Relabel P (Glue.pairing Q) := ⟨numbering,compat⟩
  let stages := Actual.tower seven rel
  letI := (canonical Q rel).count
  letI := Marking.countable_edges (canonical Q rel).R
  choose point bound cap using actual_capped seven rel
  have compatible := (canonical Q rel).up.stages_of_chosen stages.exhaustion point bound
    stages.sectors_full
  obtain ⟨lengths,limit,subseq,mono,tends⟩ := (canonical Q rel).up.limit_data seven compatible
  have deck := stages.deck_development point seven limit mono tends
    (Actual.shell seven rel) (fun index base cell mem => ((bound index base).2.1 cell mem).1)
  obtain ⟨d,hd,hlen,hclosed⟩ := deck.closed seven limit
  exact ⟨d,hclosed,hlen,limit_cap stages.exhaustion point cap mono tends hd⟩

end CFMPA.Quant
