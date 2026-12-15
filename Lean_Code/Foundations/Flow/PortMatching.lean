import Lean_Code.Foundations.Flow.Evolution

/-! Each physical outlet has an identifier even when two rows have equal
    mass and tariff. Match identifiers before forgetting this information. -/
namespace CFMP7.Flow
open Finset Ball
noncomputable section

variable {V : Type} [DecidableEq V] {B : Batch V} {s : Schedule B}

namespace Schedule
variable (s)

abbrev Port := Fin s.n × Fin 4

def bill (e : Fin s.n) : Edge :=
  (s.row e,edgeMass B.mid B.w s.read e)

def inlet (p : s.Port) : Inlet := (s.bill p.1,p.2)

def lands (p : s.Port) := s.dst p.1 p.2

def bills : List Edge := (univ : Finset (Fin s.n)).toList.map s.bill

def ports : List s.Port := (univ : Finset (Fin s.n)).toList.flatMap fun e =>
  [(e,0),(e,1),(e,2),(e,3)]

omit [DecidableEq V] in
theorem all_ports (p : s.Port) : p ∈ s.ports := by
  obtain ⟨e,j⟩ := p
  refine List.mem_flatMap.mpr ⟨e,mem_toList.mpr (mem_univ _),?_⟩
  fin_cases j <;> simp

omit [DecidableEq V] in
theorem billed : s.ports.map s.inlet = s.bills.flatMap outlets := by
  rw [ports,bills,List.map_flatMap,List.flatMap_map]
  rfl

/-- At each used destination list the nonzero ports in either local
    order, so a merge can respect the orientation of its face. -/
structure Receipts where
  incoming : V → List s.Port
  once : ∀ i, (incoming i).Nodup
  exact_ports : ∀ i p, p ∈ incoming i ↔ s.lands p = i ∧ value (s.inlet p) ≠ 0

variable {s} (r : s.Receipts)

def Receipts.recv (i : V) := (r.incoming i).map s.inlet

omit [DecidableEq V] in
theorem Receipts.distinct {vs : List V} (hn : vs.Nodup) :
    (vs.flatMap r.incoming).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => r.once i,?_⟩
  refine List.Pairwise.imp_of_mem ?_ hn
  intro i j _ _ h p hp hp'
  exact h (((r.exact_ports i p).mp hp).1.symm.trans ((r.exact_ports j p).mp hp').1)

private theorem unused_of_subperm {α : Type} {a b : List α} (h : a.Subperm b) :
    ∃ c, (a ++ c).Perm b := by
  obtain ⟨l,hl,hs⟩ := h
  obtain ⟨c,hc⟩ := hs.exists_perm_append
  exact ⟨c, (hc.trans (hl.append_right _)).symm⟩

omit [DecidableEq V] in
theorem Receipts.matching {vs : List V} (hn : vs.Nodup) {es : List Edge}
    (hs : s.bills.Subperm es) :
    ∃ unused, (vs.flatMap r.recv ++ unused).Perm (es.flatMap outlets) := by
  obtain ⟨p,hp⟩ := unused_of_subperm ((r.distinct hn).subperm
    (show vs.flatMap r.incoming ⊆ s.ports from fun x _ => s.all_ports x))
  obtain ⟨q,hq⟩ := unused_of_subperm hs
  have hm := hp.map s.inlet
  rw [List.map_append,s.billed,List.map_flatMap] at hm
  have he := hq.flatMap_right outlets
  rw [List.flatMap_append] at he
  refine ⟨p.map s.inlet ++ q.flatMap outlets,?_⟩
  rw [← List.append_assoc]
  exact (hm.append_right _).trans he

theorem Receipts.amount (i : V) :
    load s.next i = load B i + ((r.recv i).map value).sum := by
  rw [s.received, add_right_inj, Receipts.recv, List.map_map,
    ← List.sum_toFinset _ (r.once i)]
  have he : (r.incoming i).toFinset =
      univ.filter (fun p : s.Port => s.lands p = i ∧ value (s.inlet p) ≠ 0) := by
    ext p
    simp [r.exact_ports]
  rw [he,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change edgeMass B.mid B.w s.read e * (if s.dst e k = i then fraction (s.row e) k else 0)
    = if s.dst e k = i ∧ value (s.inlet (e,k)) ≠ 0 then value (s.inlet (e,k)) else 0
  by_cases h : s.dst e k = i
  · rw [if_pos h]
    change value (s.inlet (e,k)) = _
    split
    · rfl
    · rename_i hn
      exact not_not.mp fun he => hn ⟨h,he⟩
  · simp [h]

theorem Receipts.fresh_amount (hw : ∀ k, 0 ≤ B.w k) {i : V} (hi : i ∉ support B.mid B.w) :
    load s.next i = ((r.recv i).map value).sum := by
  have hz : load B i = 0 := le_antisymm
    (le_of_not_gt fun h => hi ((through_pos _ _ hw i).mp h))
    (sum_nonneg fun k _ => mul_nonneg (hw k) (Nat.cast_nonneg _))
  rw [r.amount,hz,zero_add]

end Schedule
end
end CFMP7.Flow
