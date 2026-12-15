import Lean_Code.Foundations.Flow.LocalCharges

/-! Initial single star, with an arbitrary subset of its fourteen
    spokes active, including simultaneous shared face hits. -/
namespace CFMP7.Flow
open Finset Ball Side Row
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {x y : V}

namespace Spokes

abbrev I := Fin 7 × Fin 2

def number (A : Finset I) := Fintype.equivFin ↥A

def read (A : Finset I) (i : I) : Option (Fin (Fintype.card ↥A)) :=
  if h : i ∈ A then some (number A ⟨i,h⟩) else none

theorem read_iff (A : Finset I) (i : I) (e : Fin (Fintype.card ↥A)) :
    read A i = some e ↔ i = ((number A).symm e).val := by
  by_cases h : i ∈ A
  · rw [read,dif_pos h,Option.some.injEq,← (number A).symm.injective.eq_iff,
      Equiv.symm_apply_apply, ← Subtype.val_inj]
  · rw [read,dif_neg h]
    simp [show i ≠ ((number A).symm e).val from
      fun he => h (he.symm ▸ ((number A).symm e).property)]

def schedule (a : Fin 7 → V) (A : Finset I) (d : I → Fin 4 → V) :
    Schedule (sevenBatch a) where
  n := Fintype.card ↥A
  read := fun j k => read A (j,k)
  row := fun _ => two N N
  dst := fun e => d ((number A).symm e).val

variable {a : Fin 7 → V} {A : Finset I} {d : I → Fin 4 → V}

omit [DecidableEq V] in
theorem bill (e : Fin (Fintype.card ↥A)) :
    (schedule a A d).bill e = (two N N,1/7) := by
  refine Prod.ext rfl ?_
  change (∑ j : Fin 7, ∑ k : Fin 2, if read A (j,k) = some e then (1:ℝ)/7 else 0) = 1/7
  rw [← Fintype.sum_prod_type (fun i : I => if read A i = some e then (1:ℝ)/7 else 0)]
  simp [read_iff]

omit [DecidableEq V] in
theorem bills (a : Fin 7 → V) (A : Finset I) (d : I → Fin 4 → V) :
    (schedule a A d).bills.Subperm singleSeed := by
  apply List.Sublist.subperm
  unfold singleSeed Schedule.bills
  apply List.sublist_replicate_iff.mpr
  refine ⟨Fintype.card ↥A,?_,List.eq_replicate_iff.mpr ⟨?_,?_⟩⟩
  · simpa [I] using card_le_univ A
  · simp [schedule]
  · intro b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    exact bill e

def left (x : V) (a : Fin 7 → V) (i : I) := if i.2 = 0 then x else a i.1
def right (y : V) (a : Fin 7 → V) (i : I) := if i.2 = 0 then a i.1 else y

structure Layout (D : Ball.Complex V) (x y : V) (a : Fin 7 → V) (A : Finset I)
    (d : I → Fin 4 → V) : Prop where
  fixed : ∀ i ∉ A, rim D (left x a i) (right y a i)
  split : ∀ i ∈ A, inner D (left x a i) (right y a i) ∧
    ∀ k, face D (left x a i) (right y a i) (d i k)
  fresh : ∀ i ∈ A, ∀ k j, d i k ≠ a j
  shared : ∀ i ∈ A, ∀ j ∈ A, ∀ k l, (i,k) ≠ (j,l) → d i k = d j l →
    (k = 2 ∨ k = 3) ∧ ∀ u ∈ A, ∀ m, d u m = d i k → (u,m) = (i,k) ∨ (u,m) = (j,l)

variable (h : Layout D x y a A d)

omit [DecidableEq V] in
include h in
theorem Layout.reads : (schedule a A d).Reads D (fun _ => (x,y)) := by
  intro j _
  have aux (i : I) : match read A i with
      | none => rim D (left x a i) (right y a i)
      | some e => inner D (left x a i) (right y a i) ∧
        ∀ k, face D (left x a i) (right y a i) ((schedule a A d).dst e k) := by
    by_cases hn : i ∈ A
    · simpa [read,hn,schedule] using h.split i hn
    · simpa [read,hn] using h.fixed i hn
  have h0 := aux (j,0)
  have h1 := aux (j,1)
  change (schedule a A d).Along D y x [a j] (fun k => read A (j,k))
  rw [Schedule.Along,Schedule.Along]
  constructor
  · cases h' : read A (j,0) <;> simpa [left,right,h'] using h0
  · cases h' : read A (j,1) <;> simpa [left,right,h'] using h1

include h in
theorem Layout.isFresh : (schedule a A d).Fresh := by
  intro e k hi
  rw [seven_support] at hi
  obtain ⟨j,_,he⟩ := mem_image.mp hi
  exact h.fresh _ ((number A).symm e).property k j he.symm

omit [DecidableEq V] in
include h in
theorem Layout.binary : (schedule a A d).Binary := by
  apply Schedule.binary_nn (fun _ => rfl)
  let f : (schedule a A d).Port → I × Fin 4 := fun p => (((number A).symm p.1).val,p.2)
  have hi : Function.Injective f := by
    intro p q he
    exact Prod.ext ((number A).symm.injective (Subtype.ext (congrArg Prod.fst he)))
      (congrArg (fun z : I × Fin 4 => z.2) he)
  intro p q hn he
  have hh := h.shared _ ((number A).symm p.1).property _ ((number A).symm q.1).property
    p.2 q.2 (hi.ne hn) he
  exact ⟨hh.1,fun z hz => (hh.2 _ ((number A).symm z.1).property z.2 hz).imp
    (fun h => hi h) (fun h => hi h)⟩

include h in
theorem Layout.charges : Nonempty ((schedule a A d).Charges singleSeed) :=
  h.binary.charges (bills a A d)

def closes (D : Ball.Complex V) (x y : V) (a : Fin 7 → V) (A : Finset I)
    (d : I → Fin 4 → V) :=
  ∀ i ∈ A, ∀ k, rim D (left x a i) (d i k) ∧ rim D (d i k) (right y a i)

omit [DecidableEq V] in
include h in
theorem Layout.frozen (hc : closes D x y a A d) :
    SingleFrozen D x y (schedule a A d).next := by
  rintro ⟨j,g⟩ _
  let f (k : Fin 2) := ((schedule a A d).plan j k).insert (g k)
  have aux (k : Fin 2) :
      (f k = [] ∧ rim D (left x a (j,k)) (right y a (j,k))) ∨
      ∃ z, f k = [z] ∧ rim D (left x a (j,k)) z ∧ rim D z (right y a (j,k)) := by
    by_cases hn : (j,k) ∈ A
    · refine .inr ⟨d (j,k) (g k),?_,hc _ hn (g k)⟩
      simp [f,Schedule.plan,sharedPlan,schedule,read,hn,Gap.insert]
    · refine .inl ⟨?_,h.fixed _ hn⟩
      simp [f,Schedule.plan,sharedPlan,schedule,read,hn,Gap.insert]
  have h0 := aux 0
  have h1 := aux 1
  simp [left,right] at h0 h1
  change (x :: ((f 0 ++ a j :: f 1) ++ [y])).IsChain (rim D)
  rcases h0 with ⟨h0,hx⟩|⟨z,h0,hx,hz⟩ <;>
    rcases h1 with ⟨h1,hy⟩|⟨w,h1,hy,hw⟩ <;>
      simp_all

include h in
theorem Layout.routes (ha : Function.Injective a) (hc : closes D x y a A d) :
    SingleRoutes D x y := by
  let s := schedule a A d
  obtain ⟨c⟩ := h.charges
  have hw : ∀ i, 0 ≤ (sevenBatch a).w i := fun i => by change (0:ℝ) ≤ 1/7; norm_num
  have he (i : V) (hi : i ∈ univ.image a) : load s.next i = 1/7 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [h.isFresh.unchanged (by rw [seven_support]; exact mem_image_of_mem _ hj)]
    exact seven_load ha j
  have hs : univ.image a ⊆ support s.next.mid s.next.w := by
    intro i hi
    apply (through_pos _ _ (s.nonneg hw) _).mp
    exact (show (0:ℝ) < 1/7 by norm_num).trans_eq (he i hi).symm
  obtain ⟨unused,hm⟩ := c.r.matching (nodup_toList s.added) c.available
  refine ⟨s.next,univ.image a,s.added.toList,s.nonneg hw,s.mass.trans (seven_mass a),
    by simp [card_image_of_injective _ ha],he,?_,nodup_toList _,?_,?_,h.frozen hc⟩
  · have tr : Trace (load s.next) singleSeed (s.added.toList ++ []) := by
      refine .step c.r.recv c.send unused hm ?_ ?_ (List.nil_sublist _) (.stop _)
      · exact fun _ hi => c.fan hw (mem_toList.mp hi)
      · exact fun _ hi => (through_pos _ _ (s.nonneg hw) _).mpr (mem_sdiff.mp (mem_toList.mp hi)).1
    rw [List.append_nil] at tr
    exact tr
  · rw [toList_toFinset,Schedule.added,seven_support]
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  · rw [toList_toFinset,Schedule.added,seven_support]
    exact union_sdiff_of_subset hs

end Spokes
end
end CFMP7.Flow
