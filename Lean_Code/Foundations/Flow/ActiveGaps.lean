import Lean_Code.Foundations.Flow.PortMatching

/-! Read each actual gap of a positive route, including repeated gaps.
    Active positions carry their triangle in D, inactive ones lie on the rim.
    A nonterminal batch has an edge of positive total mass. -/
namespace CFMP7.Flow
open Finset Ball
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V} {f : Split V}
  {B : Batch V} {s : Schedule B}

namespace Schedule
variable (s)

def Along (D : Ball.Complex V) (y : V) :
    (x : V) → (l : List V) → (Fin (l.length+1) → Option (Fin s.n)) → Prop
  | x, [], g => match g 0 with
    | none => rim D x y
    | some e => inner D x y ∧ ∀ k, face D x y (s.dst e k)
  | x, z::zs, g =>
    (match g 0 with
     | none => rim D x z
     | some e => inner D x z ∧ ∀ k, face D x z (s.dst e k)) ∧
    Along D y z zs (fun j => g j.succ)

def Reads (D : Ball.Complex V) (a : B.Path → V × V) :=
  ∀ k, 0 < B.w k → s.Along D (a k).2 (a k).1 (B.mid k) (s.read k)

def Terminal (D : Ball.Complex V) (a : B.Path → V × V) :=
  ∀ k, 0 < B.w k → ((a k).1 :: (B.mid k ++ [(a k).2])).IsChain (rim D)

def Fresh := ∀ e k, s.dst e k ∉ support B.mid B.w

def Avoids (v : Tet V) (f : Split V) :=
  ∀ e k, s.dst e k ∉ Set.range v ∧ s.dst e k ∉ old f

variable {s} {a : B.Path → V × V}

omit [DecidableEq V] in
theorem Along.stopped {x y : V} {l : List V} {g : Fin (l.length+1) → Option (Fin s.n)}
    (h : s.Along D y x l g) (hg : ∀ j, g j = none) :
    (x :: (l ++ [y])).IsChain (rim D) := by
  induction l generalizing x with
  | nil =>
    rw [Along,hg] at h
    simpa using h
  | cons z zs ih =>
    rw [Along,hg] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, ih h.2 (fun j => hg j.succ)⟩

omit [DecidableEq V] in
theorem Reads.live (r : s.Reads D a) (hw : ∀ k, 0 ≤ B.w k)
    (hz : ¬ Terminal (B := B) D a) :
    ∃ e, 0 < edgeMass B.mid B.w s.read e := by
  by_contra! h
  apply hz
  intro p hp
  refine (r p hp).stopped ?_
  intro j
  cases hj : s.read p j with
  | none => rfl
  | some e =>
    have hn (k : B.Path) (i : Fin ((B.mid k).length+1)) :
        0 ≤ if s.read k i = some e then B.w k else 0 := by
      split <;> first | exact hw k | exact le_rfl
    have hh := single_le_sum (fun k _ => sum_nonneg (s := univ) (fun i _ => hn k i)) (mem_univ p)
    have hh' := (single_le_sum (fun i _ => hn p i) (mem_univ j)).trans (hh.trans (h e))
    rw [if_pos hj] at hh'
    exact (hp.not_ge hh').elim

theorem Along.legal {x y : V} {l : List V} {g : Fin (l.length+1) → Option (Fin s.n)}
    (h : s.Along D y x l g) (ho : s.Avoids v f) (c : Fin (l.length+1) → Fin 4) :
    Legal D v f y x l (fun j =>
      match g j with
      | none => []
      | some e => [s.dst e (c j)]) := by
  induction l generalizing x with
  | nil =>
    rw [Along] at h
    rw [Legal]
    cases he : g 0 with
    | none => exact .keep
    | some e =>
      rw [he] at h
      exact .via h.1 (h.2 _) (ho _ _).1 (ho _ _).2
  | cons z zs ih =>
    rw [Along] at h
    rw [Legal]
    refine ⟨?_,ih h.2 (fun j => c j.succ)⟩
    cases he : g 0 with
    | none => exact .keep
    | some e =>
      have hh := h.1
      rw [he] at hh
      exact .via hh.1 (hh.2 _) (ho _ _).1 (ho _ _).2

theorem Reads.legal (r : s.Reads D (fun k => Ball.ends v (B.tag k)))
    (hw : ∀ k, 0 ≤ B.w k) (ho : s.Avoids v f) : Admissible D v f B s.plan := by
  intro c hc
  have hp : 0 < B.w c.1 := by
    rcases (hw c.1).eq_or_lt with he|ht
    · simp [newWeight,branchMass,← he] at hc
    exact ht
  have ht := (r _ hp).legal ho c.2
  have he : (fun j => (s.plan c.1 j).insert (c.2 j)) =
      (fun j => match s.read c.1 j with
      | none => []
      | some e => [s.dst e (c.2 j)]) := by
    funext j
    unfold plan sharedPlan
    cases s.read c.1 j <;> rfl
  rw [he]
  exact ht

theorem Fresh.unchanged (hf : s.Fresh) {i : V} (hi : i ∈ support B.mid B.w) :
    load s.next i = load B i := by
  have hn (e k) : s.dst e k ≠ i := fun h => hf e k (h.symm ▸ hi)
  rw [s.received]
  simp [hn]

omit [DecidableEq V] in
theorem nonneg (s : Schedule B) (hw : ∀ k, 0 ≤ B.w k) : ∀ k, 0 ≤ s.next.w k :=
  weight_nonneg _ _ _ hw

omit [DecidableEq V] in
theorem mass (s : Schedule B) : ∑ k, s.next.w k = ∑ k, B.w k := by
  change (∑ k : Child B.mid, newWeight B.mid s.plan B.w k) = _
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun p _ => branch_total _ (B.w p) fun j => (s.plan p j).total

theorem Fresh.grows (hf : s.Fresh) (hw : ∀ k, 0 ≤ B.w k)
    (he : ∃ e, 0 < edgeMass B.mid B.w s.read e) :
    support B.mid B.w ⊂ support s.next.mid s.next.w := by
  refine ⟨?_,?_⟩
  · intro i hi
    apply (through_pos _ _ (s.nonneg hw) _).mp
    change 0 < load s.next i
    rw [hf.unchanged hi]
    exact (through_pos _ _ hw _).mpr hi
  obtain ⟨e,he⟩ := he
  obtain ⟨k,hk⟩ : ∃ k, 0 < fraction (s.row e) k := by
    by_contra! h
    have hh := sum_nonpos (s := univ) (fun k _ => h k)
    rw [fraction_total] at hh
    exact one_pos.not_ge hh
  let i := s.dst e k
  have h0 (j : Fin s.n) : 0 ≤ edgeMass B.mid B.w s.read j := by
    refine sum_nonneg fun p _ => sum_nonneg fun a _ => ?_
    split
    · exact hw _
    · exact le_rfl
  have h1 (j : Fin s.n) (a : Fin 4) :
      0 ≤ if s.dst j a = i then fraction (s.row j) a else 0 := by
    split
    · exact fraction_nonneg _ _
    · exact le_rfl
  have h2 : 0 < ∑ a, if s.dst e a = i then fraction (s.row e) a else 0 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun a _ => h1 e a) (mem_univ k))
    simpa [i] using hk
  intro hsub
  apply hf e k
  apply hsub
  apply (through_pos _ _ (s.nonneg hw) _).mp
  change 0 < load s.next i
  rw [s.received]
  have h3 : 0 ≤ load B i := sum_nonneg fun p _ => mul_nonneg (hw p) (Nat.cast_nonneg _)
  exact add_pos_of_nonneg_of_pos h3 ((mul_pos he h2).trans_le (single_le_sum
    (fun j _ => mul_nonneg (h0 j) (sum_nonneg fun a _ => h1 j a)) (mem_univ e)))

end Schedule
end
end CFMP7.Flow
