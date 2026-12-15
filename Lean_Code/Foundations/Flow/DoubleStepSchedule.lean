import Lean_Code.Foundations.Flow.DoubleStepArms
import Lean_Code.Foundations.Flow.SuccessorReads

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Annulus Finset
open scoped Classical

abbrev Slot := Arm ⊕ Arm ⊕ Fin 4
abbrev Map4 (V : Type) := Slot → Fin 4 → V
def paid : Fin 4 → Bool := fun _ => true

def ticket : Slot → Flow.Edge
  | .inl p => (row p,3/4)
  | .inr (.inl p) => (row p,3/5)
  | .inr (.inr _) => (.waist,1/8)

def allArms : List Arm := [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]
def book : List Slot := allArms.map Sum.inl ++ allArms.map (Sum.inr ∘ Sum.inl) ++
  [0,1,2,3].map (Sum.inr ∘ Sum.inr)

theorem book_paid : book.map ticket = doubleSeed paid paid := by rfl
theorem full_book : ∀ i : Slot, i ∈ book := by
  have ha (p : Arm) : p ∈ allArms := by
    obtain ⟨i,j⟩ := p
    fin_cases i <;> fin_cases j <;> simp [allArms]
  rintro (p | (p | k))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,ha p,rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,ha p,rfl⟩))
  exact List.mem_append_right _ (List.mem_map.mpr ⟨k,by fin_cases k <;> simp,rfl⟩)

def pair : Fin 4 → Fin 2 × Fin 2 := ![(0,0),(0,1),(1,0),(1,1)]
theorem pair_inj : Function.Injective pair := by unfold Function.Injective; decide

variable {V : Type} {D : Ball.Complex V} {v : Tet V} {f : Split V} {d : Map4 V}
def lhs (v : Tet V) : Axis V := ![v 0,v 1]
def rhs (v : Tet V) : Axis V := ![v 2,v 3]

def armPair (X : Axis V) (m : Marks V) (p : Arm) : V × V :=
  if p.2 = 0 then (X 0,m p.1) else (m p.1,X 1)

def ends (v : Tet V) (f : Split V) : Slot → V × V
  | .inl p => armPair (lhs v) f.x p
  | .inr (.inl p) => armPair (rhs v) f.y p
  | .inr (.inr j) => (lhs v (pair j).1,rhs v (pair j).2)

theorem waist_eq (v : Tet V) (f : Split V) (j : Fin 4) :
    ends v f (.inr (.inr j)) = waist v j := by fin_cases j <;> rfl

def live (D : Ball.Complex V) (v : Tet V) (f : Split V) : Finset Slot :=
  univ.filter fun i => inner D (ends v f i).1 (ends v f i).2

theorem live_iff {i : Slot} : i ∈ live D v f ↔ inner D (ends v f i).1 (ends v f i).2 :=
  mem_filter.trans (and_iff_right (mem_univ _))

def number (A : Finset Slot) := Fintype.equivFin ↥A
def read (A : Finset Slot) (i : Slot) :=
  if h : i ∈ A then some (number A ⟨i,h⟩) else none

theorem read_iff (A : Finset Slot) (i : Slot) (e : Fin (Fintype.card ↥A)) :
    read A i = some e ↔ i = ((number A).symm e).val := by
  by_cases h : i ∈ A
  · rw [read,dif_pos h,Option.some.injEq,← (number A).symm.injective.eq_iff,
      Equiv.symm_apply_apply,← Subtype.val_inj]
  · rw [read,dif_neg h]
    simp [show i ≠ ((number A).symm e).val from fun he => h (he.symm ▸ ((number A).symm e).property)]

def schedule (D : Ball.Complex V) (v : Tet V) (f : Split V) (d : Map4 V) : Schedule (first D v f) where
  n := Fintype.card ↥(live D v f)
  read
    | .inl j, k => read (live D v f) (.inl (j,k))
    | .inr (.inl j), k => read (live D v f) (.inr (.inl (j,k)))
    | .inr (.inr j), _ => read (live D v f) (.inr (.inr j))
  row := fun e => (ticket ((number (live D v f)).symm e).val).1
  dst := fun e => d ((number (live D v f)).symm e).val

theorem bill (e : Fin (Fintype.card ↥(live D v f))) :
    (schedule D v f d).bill e = ticket ((number (live D v f)).symm e).val := by
  refine Prod.ext rfl ?_
  have he := ((number (live D v f)).symm e).property
  generalize hg : ((number (live D v f)).symm e).val = i at he ⊢
  have hi (p) := (read_iff (live D v f) p e).trans (show _ ↔ p = i by rw [hg])
  rcases i with p | (p | j)
  · obtain ⟨j,k⟩ := p
    fin_cases k <;> simp [Schedule.bill,edgeMass,first,schedule,Fintype.sum_sum_type,seed,hi,ticket,base]
  · obtain ⟨j,k⟩ := p
    fin_cases k <;> simp [Schedule.bill,edgeMass,first,schedule,Fintype.sum_sum_type,seed,hi,ticket,base]
  · have hh : active D v j = true := by simpa [live_iff,waist_eq,active] using he
    simp [Schedule.bill,edgeMass,first,schedule,Fintype.sum_sum_type,seed,hi,ticket,base,hh]

theorem bills (D : Ball.Complex V) (v : Tet V) (f : Split V) (d : Map4 V) :
    (schedule D v f d).bills.Subperm (doubleSeed paid paid) := by
  let A := live D v f
  let g : Fin (Fintype.card ↥A) → Slot := fun e => ((number A).symm e).val
  have hg : Function.Injective g := Subtype.val_injective.comp (number A).symm.injective
  have hn := (nodup_toList (univ : Finset (Fin (Fintype.card ↥A)))).map hg
  obtain ⟨t,ht,hu⟩ := hn.subperm (show univ.toList.map g ⊆ book from fun i _ => full_book i)
  rw [← book_paid,Schedule.bills,show (schedule D v f d).bill = ticket ∘ g from
    funext (bill (D:=D) (v:=v) (f:=f) (d:=d)),
    ← List.map_map]
  exact ⟨_,ht.map ticket,hu.map ticket⟩

structure LegalMap (D : Ball.Complex V) (v : Tet V) (f : Split V) (d : Map4 V) : Prop where
  edge : ∀ i, Wave.Edge D (ends v f i).1 (ends v f i).2
  via : ∀ i ∈ live D v f, ∀ k, face D (ends v f i).1 (ends v f i).2 (d i k)

theorem LegalMap.reads (h : LegalMap D v f d) :
    (schedule D v f d).Reads D (fun k => Ball.ends v ((first D v f).tag k)) := by
  have aux (i : Slot) : Schedule.Successors.Good D (schedule D v f d).dst
      (ends v f i).1 (ends v f i).2 (read (live D v f) i) := by
    by_cases hn : i ∈ live D v f
    · rw [read,dif_pos hn,Schedule.Successors.Good]
      exact ⟨live_iff.mp hn,by simpa [schedule] using h.via i hn⟩
    rw [read,dif_neg hn,Schedule.Successors.Good]
    exact Classical.byContradiction fun hr => hn (live_iff.mpr ⟨(h.edge i).1,(h.edge i).2,hr⟩)
  rintro (j | (j | j)) _
  · change (schedule D v f d).Along D (v 1) (v 0) [f.x j] (fun k => read (live D v f) (.inl (j,k)))
    rw [Schedule.Along,Schedule.Along]
    constructor
    · have hh := aux (.inl (j,0)); cases he : read (live D v f) (.inl (j,0)) <;>
        rw [he,Schedule.Successors.Good] at hh <;> exact hh
    · rw [show (0 : Fin 1).succ = 1 from rfl]
      have hh := aux (.inl (j,1)); cases he : read (live D v f) (.inl (j,1)) <;>
        rw [he,Schedule.Successors.Good] at hh <;> exact hh
  · change (schedule D v f d).Along D (v 3) (v 2) [f.y j] (fun k => read (live D v f) (.inr (.inl (j,k))))
    rw [Schedule.Along,Schedule.Along]
    constructor
    · have hh := aux (.inr (.inl (j,0))); cases he : read (live D v f) (.inr (.inl (j,0))) <;>
        rw [he,Schedule.Successors.Good] at hh <;> exact hh
    · rw [show (0 : Fin 1).succ = 1 from rfl]
      have hh := aux (.inr (.inl (j,1))); cases he : read (live D v f) (.inr (.inl (j,1))) <;>
        rw [he,Schedule.Successors.Good] at hh <;> exact hh
  · change (schedule D v f d).Along D (waist v j).2 (waist v j).1 []
      (fun _ => read (live D v f) (.inr (.inr j)))
    rw [Schedule.Along]
    have hh := aux (.inr (.inr j))
    rw [waist_eq] at hh
    cases he : read (live D v f) (.inr (.inr j)) <;> rw [he,Schedule.Successors.Good] at hh <;> exact hh

end CFMP7.Flow.DoubleStep
