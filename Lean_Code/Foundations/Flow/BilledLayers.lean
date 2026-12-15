import Lean_Code.Foundations.Flow.ActiveGaps
import Lean_Code.Foundations.Flow.LinkSeeds

/-! Local physical receipts are enough to advance a double or a single star.
    Later freezes are free because only the next *used* bills need match. -/
namespace CFMP7.Flow
open Finset Ball
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V} {f : Split V}
  {B : Batch V} {s : Schedule B} {es : List Edge}

namespace Schedule
variable (s)

structure Charges (es : List Edge) where
  r : s.Receipts
  available : s.bills.Subperm es
  send : V → List Edge
  localFan : ∀ i, r.recv i ≠ [] → Fan (r.recv i) (send i) ((r.recv i).map value).sum

def added := support s.next.mid s.next.w \ support B.mid B.w

variable {s} (c : s.Charges es)

def Charges.next := s.added.toList.flatMap c.send

theorem Charges.fan (hw : ∀ k, 0 ≤ B.w k) {i : V} (hi : i ∈ s.added) :
    Fan (c.r.recv i) (c.send i) (load s.next i) := by
  obtain ⟨hn,ho⟩ := mem_sdiff.mp hi
  have hh : 0 < load s.next i := (through_pos _ _ (s.nonneg hw) _).mpr hn
  rw [c.r.fresh_amount hw ho] at hh ⊢
  refine c.localFan i ?_
  intro h
  simp [h] at hh

theorem Avoids.same_fresh (h : s.Avoids v f) (hw : ∀ k, 0 ≤ B.w k) :
    s.freshSet f = s.added := by
  ext i
  simp only [freshSet,marks,added,mem_sdiff]
  constructor
  · exact fun ⟨⟨hn,ho⟩,hh⟩ => ⟨hn,fun hi => hh ⟨hi,ho⟩⟩
  rintro ⟨hn,ho⟩
  refine ⟨⟨hn,?_⟩,fun hh => ho hh.1⟩
  intro hi
  have hh : 0 < load s.next i := (through_pos _ _ (s.nonneg hw) _).mpr hn
  have hz (e k) : s.dst e k ≠ i := fun he => (h e k).2 (he.symm ▸ hi)
  rw [s.received] at hh
  simp [hz] at hh
  exact ho ((through_pos _ _ hw _).mp hh)

theorem Charges.round (h : Process D v f B) (hz : ¬ Frozen D v B)
    (r : s.Reads D (fun k => Ball.ends v (B.tag k)))
    (hf : s.Fresh) (ho : s.Avoids v f) :
    ∃ t : Round D v f B es, t.s = s ∧ t.nextEdges = c.next := by
  have he := ho.same_fresh h.nonneg
  obtain ⟨unused,hm⟩ := c.r.matching (nodup_toList s.added) c.available
  refine ⟨⟨s,r.legal h.nonneg ho,?_,?_,c.r.recv,c.send,unused,c.next,?_,?_,?_⟩,rfl,rfl⟩
  · intro i hi e k he'
    exact hf e k (he'.symm ▸ (mem_sdiff.mp hi).1)
  · rw [he]
    exact sdiff_nonempty.mpr (hf.grows h.nonneg (r.live h.nonneg hz)).2
  · rwa [he]
  · rw [he]
    exact fun i hi => c.fan h.nonneg hi
  · rw [he]
    exact List.Sublist.refl _

end Schedule

variable {P : Batch V → List Edge → Prop} {x y : V}

theorem advances_of_charges
    (step : ∀ B es, Process D v f B → P B es → ¬ Frozen D v B →
      ∃ (s : Schedule B) (c : s.Charges es), s.Reads D (fun k => Ball.ends v (B.tag k)) ∧
        s.Fresh ∧ s.Avoids v f ∧ P s.next c.next) :
    Advances D v f P := by
  intro B es h hp hz
  obtain ⟨s,c,r,hf,ho,h'⟩ := step B es h hp hz
  obtain ⟨t,he,hn⟩ := c.round h hz r hf ho
  exact ⟨t,by rw [he,hn]; exact h'⟩

def SingleAdvances (D : Ball.Complex V) (x y : V) (P : Batch V → List Edge → Prop) : Prop :=
  ∀ B es, (∀ k, 0 ≤ B.w k) → (∑ k, B.w k) = 1 → P B es → ¬ SingleFrozen D x y B →
    ∃ (s : Schedule B) (c : s.Charges es),
      s.Reads D (fun _ => (x,y)) ∧ s.Fresh ∧ P s.next c.next

variable [Fintype V]

theorem single_finish {B : Batch V} {es : List Edge} (step : SingleAdvances D x y P)
    (hw : ∀ k, 0 ≤ B.w k) (hm : (∑ k, B.w k) = 1) (h : P B es) :
    ∃ C : Batch V, (∀ k, 0 ≤ C.w k) ∧ (∑ k, C.w k) = 1 ∧ SingleFrozen D x y C ∧
      (∀ i ∈ support B.mid B.w, load C i = load B i) ∧
      ∃ vs : List V, vs.Nodup ∧ vs.toFinset = support C.mid C.w \ support B.mid B.w ∧
        Trace (load C) es vs := by
  by_cases hz : SingleFrozen D x y B
  · exact ⟨B,hw,hm,hz,fun _ _ => rfl,[],List.nodup_nil,by simp,.stop _⟩
  obtain ⟨s,c,r,hf,h'⟩ := step B es hw hm h hz
  have grow := hf.grows hw (r.live hw hz)
  obtain ⟨C,hwC,hmC,hzC,he,vs,hn,hv,tr⟩ :=
    single_finish step (s.nonneg hw) (s.mass.trans hm) h'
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
  refine ⟨C,hwC,hmC,hzC,fun i hi => (he i (grow.1 hi)).trans (hf.unchanged hi),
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

theorem single_of_layers (q : Qualified D) (hi : inner D x y)
    (layers : ∀ a : Fin 7 → V, Function.Injective a → (∀ i, face D x y (a i)) →
      ∃ P : Batch V → List Edge → Prop, P (sevenBatch a) singleSeed ∧ SingleAdvances D x y P) :
    SingleRoutes D x y := by
  obtain ⟨a,ha,hm⟩ := inner_seven q hi
  obtain ⟨P,h,step⟩ := layers a ha hm
  obtain ⟨C,hwC,hmC,hzC,he,vs,hn,hv,tr⟩ :=
    single_finish step (fun _ => by change (0:ℝ) ≤ 1/7; norm_num) (seven_mass a) h
  rw [seven_support] at hv he
  have hh (i : V) (hi : i ∈ univ.image a) : through C.mid C.w i = 1/7 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (he _ (mem_image_of_mem _ hj)).trans (seven_load ha j)
  refine ⟨C,_,vs,hwC,hmC,by simp [card_image_of_injective _ ha],hh,tr,hn,?_,?_,hzC⟩
  · rw [hv]
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  · rw [hv]
    have hs : univ.image a ⊆ support C.mid C.w := by
      intro i hi
      exact (through_pos _ _ hwC _).mp (by rw [hh i hi]; norm_num)
    exact union_sdiff_of_subset hs

end
end CFMP7.Flow
