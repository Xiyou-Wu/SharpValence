import Lean_Code.Proofs.Quant.Routes

/-! A five-mark flow around the opposite edge. Two designated corners
are excluded from the start and all further insertions. This strengthens
the terminating CFMP7 single_finish to retain the support invariant. -/
noncomputable section
namespace CFMPA.Quant.Star
open CFMP7 CFMP7.Flow CFMP7.Ball Finset Real
open CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {x y : V}

section
variable [Fintype V] {P : Batch V → List Flow.Edge → Prop}
theorem reserve_finish {B : Batch V} {es : List Flow.Edge} (step : SingleAdvances D x y P)
    (hw : ∀ k, 0 ≤ B.w k) (hm : (∑ k, B.w k) = 1) (h : P B es) :
    ∃ C : Batch V, (∀ k, 0 ≤ C.w k) ∧ (∑ k, C.w k) = 1 ∧ SingleFrozen D x y C ∧ (∃ next, P C next) ∧
      (∀ i ∈ support B.mid B.w, load C i = load B i) ∧
      ∃ vs : List V, vs.Nodup ∧ vs.toFinset = support C.mid C.w \ support B.mid B.w ∧
        Trace (load C) es vs := by
  by_cases hz : SingleFrozen D x y B
  · exact ⟨B,hw,hm,hz,⟨es,h⟩,fun _ _ => rfl,[],List.nodup_nil,by simp,.stop _⟩
  obtain ⟨s,c,r,hf,h'⟩ := step B es hw hm h hz
  have grow := hf.grows hw (r.live hw hz)
  obtain ⟨C,hwC,hmC,hzC,prop,he,vs,hn,hv,tr⟩ :=
    reserve_finish step (s.nonneg hw) (s.mass.trans hm) h'
  have hsub : support s.next.mid s.next.w ⊆ support C.mid C.w := by
    intro i hi
    apply (through_pos _ _ hwC _).mp
    change 0 < load C i
    rw [he i hi]
    exact (through_pos _ _ (s.nonneg hw) _).mpr hi
  have hnow (i : V) : i ∈ s.added.toList ↔
      i ∈ support s.next.mid s.next.w ∧ i ∉ support B.mid B.w := by
    simp [Schedule.added]
  have hlater (i : V) : i ∈ vs ↔
      i ∈ support C.mid C.w ∧ i ∉ support s.next.mid s.next.w := by
    rw [← List.mem_toFinset, hv, mem_sdiff]
  refine ⟨C,hwC,hmC,hzC,prop,fun i hi => (he i (grow.1 hi)).trans (hf.unchanged hi),
    s.added.toList ++ vs,?_,?_,?_⟩
  · exact List.nodup_append.mpr ⟨nodup_toList _,hn,
      fun i hi j hj heq => ((hlater i).mp (heq.symm ▸ hj)).2 ((hnow i).mp hi).1⟩
  · ext i
    rw [List.mem_toFinset,List.mem_append,hnow,hlater,mem_sdiff]
    constructor
    · rintro (⟨hi,ho⟩ | ⟨hi,ho⟩)
      · exact ⟨hsub hi,ho⟩
      · exact ⟨hi,fun hh => ho (grow.1 hh)⟩
    · rintro ⟨hi,ho⟩
      by_cases hh : i ∈ support s.next.mid s.next.w
      · exact .inl ⟨hh,ho⟩
      · exact .inr ⟨hi,hh⟩
  · obtain ⟨unused,hmatch⟩ := c.r.matching (nodup_toList s.added) c.available
    refine .step c.r.recv c.send unused hmatch ?_ ?_ (List.Sublist.refl _) tr
    · intro i hi
      rw [he i ((hnow i).mp hi).1]
      exact c.fan hw (mem_toList.mp hi)
    · intro i hi
      exact (through_pos _ _ hwC i).mpr (hsub ((hnow i).mp hi).1)
termination_by Fintype.card V - (support B.mid B.w).card
decreasing_by
  have := Finset.card_lt_card grow
  have := Finset.card_le_univ (support s.next.mid s.next.w)
  omega
end

variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {P : Realization.Pairing T}
open ShellRoute DoubleStep

def Keep (src : Stage Q) [DecidableEq src.V] (u v : src.V) (avoid : Set src.V)
    (batch : Batch src.V) (bills : List Flow.Edge) : Prop :=
  (∀ i ∈ support batch.mid batch.w, i ∉ avoid) ∧
  (SingleFrozen src.ball u v batch ∨ ∃ (plan : Schedule batch) (pins : Pins plan),
    SinglePins.Physical src.ball u v pins ∧ plan.bills.Subperm bills ∧ board src avoid pins)

theorem keep_advances (src : Stage Q) [DecidableEq src.V]
    (large : ∀ axis, 7 ≤ target Q axis) (u v : src.V) (avoid : Set src.V)
    (hu : u ∈ avoid) (hv : v ∈ avoid) :
    SingleAdvances src.ball u v (Keep src u v avoid) := by
  intro batch bills nonneg mass running live
  obtain ⟨clear,step⟩ := running
  obtain ⟨plan,pins,physical,available,current⟩ := step.resolve_left live
  let book := Pins.ledger physical.crossed physical.binary
  refine ⟨plan,book.pay.charge available,physical.reads,physical.fresh,?_,?_⟩
  · intro point mem bad
    obtain ⟨prev,aux,rise,view,_,seen,_⟩ := current
    have off (idx slot) : plan.dst idx slot ≠ point := by
      intro he
      rw [view.lands] at he
      exact (view.place.read_ok large idx slot).2.2.1 (he.symm ▸ seen.1 bad)
    have pos : 0 < load plan.next point := (through_pos _ _ (plan.nonneg nonneg) point).mpr mem
    rw [plan.received] at pos
    simp only [if_neg (off _ _),sum_const_zero,mul_zero,add_zero] at pos
    exact clear _ ((through_pos _ _ nonneg point).mp pos) bad
  by_cases zero : pins.size src.ball = 0
  · exact .inl ((physical.frozen nonneg).mpr zero)
  obtain ⟨choices,via,off,joint,later⟩ :=
    advance large (sorts src large) current physical.binary physical.loaded nonneg
  have away : SinglePins.Off src.ball u v pins choices := fun key slot =>
    ⟨fun eq => (off key slot).1 (eq.symm ▸ hu),
      fun eq => (off key slot).1 (eq.symm ▸ hv),(off key slot).2⟩
  obtain ⟨turns,aligned⟩ := physical.arrange nonneg
  obtain ⟨index,inject,cover⟩ := pins.slots src.ball turns book nonneg physical.fresh
  exact .inr ⟨pins.after src.ball turns choices,pins.child src.ball turns choices,
    physical.child via away joint aligned,
    (pins.separate src.ball turns).bills choices inject cover,later turns⟩

def Reserved (D : Ball.Complex V) (x y a b : V) : Prop :=
  ∃ (B : Batch V) (start : Finset V) (vs : List V),
    (∀ k, 0 ≤ B.w k) ∧ (∑ k, B.w k) = 1 ∧
    start.card = 5 ∧ (∀ i ∈ start, through B.mid B.w i = 1/5) ∧
    Trace (through B.mid B.w) (seedList 5) vs ∧
    vs.Nodup ∧ Disjoint start vs.toFinset ∧
    start ∪ vs.toFinset = support B.mid B.w ∧ SingleFrozen D x y B ∧
    a ∉ start ∪ vs.toFinset ∧ b ∉ start ∪ vs.toFinset

theorem reserve (src : Stage Q) (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    {u v a b : src.V} (inside : inner src.ball u v) (ha : face src.ball u v a)
    (hb : face src.ball u v b) : Reserved src.ball u v a b := by
  have large := StepTower.high seven rel
  obtain ⟨marks,inj,faces⟩ := link_embedding (link src.ball u v \ {a,b}) (n := 5) (by
    have hs := (src.ok.2.2.2 _ _ inside).trans (valence_le_link src.ok inside.1)
    have hc : ({a,b} : Finset src.V).card ≤ 2 := by
      simpa only [card_singleton] using card_insert_le a ({b} : Finset src.V)
    exact le_trans (by omega) (le_card_sdiff {a,b} (link src.ball u v)))
  obtain ⟨prev,⟨seed⟩⟩ := Star.single seven rel (src:=src) inside inj
    (fun i => mem_link.mp (mem_sdiff.mp (faces i)).1)
  obtain ⟨aux,⟨step⟩⟩ := prev.rise large
  let avoid : Set src.V := {u,v,a,b}
  let initial := seed.start step
  have run : Keep src u v avoid (seedBatch marks) (seedList 5) := by
    refine ⟨?_,.inr ⟨_,initial.pins,initial.physical,bills marks (activeSpokes src.ball u v marks) (seed.pick step),
      prev,aux,step,seed.display step,seed.safe step,⟨?_,seed.covered.2⟩,.inl (fun _ => trivial)⟩⟩
    · rw [seed_support]
      intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      have hh := seed.faces j
      have hn := (mem_sdiff.mp (faces j)).2
      simp only [mem_insert,mem_singleton] at hn
      simp only [avoid,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact fun he => he.elim hh.2.1.symm (fun second => second.elim hh.2.2.1.symm hn)
    intro z hz
    simp only [avoid,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact seed.seen.1
    · exact seed.seen.2
    · exact seed.covers ha
    exact seed.covers hb
  obtain ⟨last,nonneg,mass,frozen,⟨_,clear,_⟩,same,points,nodup,added,trace⟩ :=
    reserve_finish (keep_advances src large u v avoid (by simp [avoid]) (by simp [avoid]))
      (fun _ => by change (0:ℝ) ≤ 1/(5:ℝ); norm_num) (seed_mass marks) run
  rw [seed_support] at same added
  have start (tip : src.V) (mem : tip ∈ univ.image marks) : through last.mid last.w tip = 1/5 := by
    obtain ⟨idx,hit,rfl⟩ := mem_image.mp mem
    simpa using (same _ (mem_image_of_mem _ hit)).trans (seed_load inj idx)
  have he : univ.image marks ∪ points.toFinset = support last.mid last.w := by
    rw [added]
    apply union_sdiff_of_subset
    intro tip mem
    exact (through_pos _ _ nonneg _).mp (by rw [start tip mem]; norm_num)
  refine ⟨last,_,points,nonneg,mass,by simp [card_image_of_injective _ inj],
    start,trace,nodup,?_,he,frozen,?_,?_⟩
  · rw [added]
    exact disjoint_left.mpr fun _ mem later => (mem_sdiff.mp later).2 mem
  · rw [he]; exact fun h => clear _ h (by simp [avoid])
  rw [he]; exact fun h => clear _ h (by simp [avoid])

end CFMPA.Quant.Star
