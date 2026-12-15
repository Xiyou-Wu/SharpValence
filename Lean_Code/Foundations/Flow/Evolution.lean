import Lean_Code.Foundations.Assembly.Sources

/-! R1 287–308, 407–424. From one step of local incidence data
    to a terminating process, its exact support, and a trace charged
    against the *final* weights of that same process. -/
namespace CFMP7.Flow
open CFMP7.Ball Finset
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V} {f : Split V}
  {B : Batch V} {es : List Edge}

def marks (f : Split V) (B : Batch V) := support B.mid B.w \ old f
def load (B : Batch V) := through B.mid B.w

/-- A layer identifies repeated traversals of an active edge by a
    common index. The tariff and the destinations depend only on this
    index. No choice is needed for frozen gaps. -/
structure Schedule (B : Batch V) where
  n : ℕ
  read : ∀ p : B.Path, Fin ((B.mid p).length + 1) → Option (Fin n)
  row : Fin n → Row
  dst : Fin n → Fin 4 → V

def Schedule.plan (s : Schedule B) := sharedPlan B.mid s.read s.row s.dst
def Schedule.next (s : Schedule B) := expand B s.plan

theorem Schedule.received (s : Schedule B) (i : V) :
    load s.next i = load B i +
      ∑ e, edgeMass B.mid B.w s.read e *
        (∑ k, if s.dst e k = i then fraction (s.row e) k else 0) :=
  edge_transport _ _ _ _ _ _

def Schedule.freshSet (s : Schedule B) (f : Split V) := marks f s.next \ marks f B

/-- Only one round is required. The receipt and fan at a fresh point
    are checked against the actual mass arriving there in that round.
    No terminal trace or global potential bound is part of the data. -/
structure Round (D : Ball.Complex V) (v : Tet V) (f : Split V)
    (B : Batch V) (es : List Edge) where
  s : Schedule B
  legal : Admissible D v f B s.plan
  fresh : ∀ i ∈ marks f B, ∀ e k, s.dst e k ≠ i
  growth : (s.freshSet f).Nonempty
  recv : V → List Inlet
  send : V → List Edge
  unused : List Inlet
  nextEdges : List Edge
  matching : ((s.freshSet f).toList.flatMap recv ++ unused).Perm (es.flatMap outlets)
  fan : ∀ i ∈ s.freshSet f, Fan (recv i) (send i) (load s.next i)
  freezing : nextEdges.Sublist ((s.freshSet f).toList.flatMap send)

theorem Round.unchanged (r : Round D v f B es) {i : V} (hi : i ∈ marks f B) :
    load r.s.next i = load B i := by
  rw [Schedule.received]
  simp [r.fresh i hi]

theorem Round.progress (r : Round D v f B es) (hp : Process D v f B) :
    marks f B ⊂ marks f r.s.next := by
  constructor
  · intro i hi
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hi
    have hh := (through_pos _ _ hp.nonneg i).mpr hm
    have hn := (hp.step r.s.plan r.legal).nonneg
    have hh' : 0 < load r.s.next i := by rw [r.unchanged hi]; exact hh
    exact mem_sdiff.mpr ⟨(through_pos _ _ hn i).mp hh', ho⟩
  · obtain ⟨i,hi⟩ := r.growth
    obtain ⟨hn,ho⟩ := mem_sdiff.mp hi
    exact fun h => ho (h hn)

/-- An invariant on the current family and the active edge list. It can
    contain the layer's combinatorial embedding and all future choices
    are quantified separately, one round at a time. -/
def Advances (D : Ball.Complex V) (v : Tet V) (f : Split V)
    (P : Batch V → List Edge → Prop) : Prop :=
  ∀ B es, Process D v f B → P B es → ¬ Frozen D v B →
    ∃ r : Round D v f B es, P r.s.next r.nextEdges

variable [Fintype V] {P : Batch V → List Edge → Prop}

theorem terminate_with_trace {B : Batch V} {es : List Edge} (step : Advances D v f P) (hp : Process D v f B) (h : P B es) :
    ∃ C : Batch V, Process D v f C ∧ Frozen D v C ∧
      (∀ i ∈ marks f B, load C i = load B i) ∧
      ∃ vs : List V, vs.Nodup ∧ vs.toFinset = marks f C \ marks f B ∧ Trace (load C) es vs := by
  by_cases hz : Frozen D v B
  · exact ⟨B,hp,hz,fun _ _ => rfl,[],List.nodup_nil,by simp,.stop _⟩
  obtain ⟨r,h'⟩ := step B es hp h hz
  have grow := r.progress hp
  have hp' : Process D v f r.s.next := hp.step r.s.plan r.legal
  obtain ⟨C,hC,hzC,he,vs,hnd,hvs,tr⟩ := terminate_with_trace step hp' h'
  let now := (r.s.freshSet f).toList
  have hnow (i : V) : i ∈ now ↔ i ∈ marks f r.s.next ∧ i ∉ marks f B := by
    simp [now, Schedule.freshSet]
  have hlater (i : V) : i ∈ vs ↔ i ∈ marks f C ∧ i ∉ marks f r.s.next := by
    rw [← List.mem_toFinset, hvs, mem_sdiff]
  have hsub : marks f r.s.next ⊆ marks f C := by
    intro i hi
    have hh := (through_pos _ _ hp'.nonneg i).mpr (mem_sdiff.mp hi).1
    have hh' : 0 < load C i := by rw [he i hi]; exact hh
    exact mem_sdiff.mpr ⟨(through_pos _ _ hC.nonneg i).mp hh', (mem_sdiff.mp hi).2⟩
  refine ⟨C,hC,hzC,fun i hi => (he i (grow.1 hi)).trans (r.unchanged hi),
    now ++ vs,?_,?_,?_⟩
  · exact List.nodup_append.mpr ⟨nodup_toList _,hnd,
      fun i hi j hj heq => ((hlater i).mp (heq.symm ▸ hj)).2 ((hnow i).mp hi).1⟩
  · ext i
    rw [List.mem_toFinset, List.mem_append, hnow, hlater, mem_sdiff]
    constructor
    · rintro (⟨hn,ho⟩ | ⟨hn,ho⟩)
      · exact ⟨hsub hn,ho⟩
      · exact ⟨hn,fun h => ho (grow.1 h)⟩
    · rintro ⟨hc,ho⟩
      by_cases hn : i ∈ marks f r.s.next
      · exact .inl ⟨hn,ho⟩
      · exact .inr ⟨hc,hn⟩
  · refine .step r.recv r.send r.unused r.matching ?_ ?_ r.freezing tr
    · intro i hi
      rw [he i ((hnow i).mp hi).1]
      exact r.fan _ (mem_toList.mp hi)
    · intro i hi
      have hm := hsub ((hnow i).mp hi).1
      exact (through_pos _ _ hC.nonneg i).mpr (mem_sdiff.mp hm).1
termination_by Fintype.card V - (marks f B).card
decreasing_by
  have := Finset.card_lt_card grow
  have := Finset.card_le_univ (marks f r.s.next)
  omega

theorem run_of_layers {b c : Fin 4 → Bool} (hs : SeedOK D v f)
    (init : P (first D v f) (doubleSeed b c)) (step : Advances D v f P) :
    Ball.Run D v := by
  obtain ⟨C,hc,hz,_,vs,hn,he,tr⟩ := terminate_with_trace step .init init
  have hz' : marks f (first D v f) = ∅ := seed_support D v f
  rw [hz', sdiff_empty] at he
  exact ⟨f,C,hs,hc,hz,b,c,vs,hn,he,tr⟩


omit [Fintype V] in
theorem Schedule.grows (s : Schedule B) (hp : Process D v f B)
    (legal : Admissible D v f B s.plan) (e : Fin s.n)
    (he : 0 < edgeMass B.mid B.w s.read e)
    (fresh : ∀ k, s.dst e k ∉ marks f B ∧ s.dst e k ∉ old f) :
    (s.freshSet f).Nonempty := by
  obtain ⟨k,hk⟩ : ∃ k, 0 < fraction (s.row e) k := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun k _ => h k)
    rw [fraction_total] at hh
    exact one_pos.not_ge hh
  let i := s.dst e k
  have hw (j : Fin s.n) : 0 ≤ edgeMass B.mid B.w s.read j := by
    refine sum_nonneg fun p _ => sum_nonneg fun a _ => ?_
    split
    · exact hp.nonneg _
    · exact le_rfl
  have hfr (j : Fin s.n) (a : Fin 4) :
      0 ≤ if s.dst j a = i then fraction (s.row j) a else 0 := by
    split
    · exact fraction_nonneg _ _
    · exact le_rfl
  have hki : 0 < ∑ a, if s.dst e a = i then fraction (s.row e) a else 0 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun a _ => hfr e a) (mem_univ k))
    simpa [i] using hk
  have hpos : 0 < load s.next i := by
    rw [s.received]
    have h0 : 0 ≤ load B i :=
      sum_nonneg fun p _ => mul_nonneg (hp.nonneg p) (Nat.cast_nonneg _)
    refine add_pos_of_nonneg_of_pos h0 ?_
    exact (mul_pos he hki).trans_le (single_le_sum
      (fun j _ => mul_nonneg (hw j) (sum_nonneg fun a _ => hfr j a)) (mem_univ e))
  have hs := (through_pos _ _ (hp.step s.plan legal).nonneg i).mp hpos
  exact ⟨i,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs,(fresh k).2⟩,(fresh k).1⟩⟩

end
end CFMP7.Flow
