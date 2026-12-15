import Lean_Code.Proofs.Quant.Star
import Lean_Code.Foundations.Flow.RiseComplete

/-! Parameterization of the CFMP7 single-star construction by the actual
number of incident tetrahedra. Only the seed is degree dependent.
All subsequent extensions use the existing policy and proofs. -/
noncomputable section
namespace CFMPA.Quant.Star
open CFMP7 CFMP7.Flow CFMP7.Ball Finset
variable {n : ℕ}

open Side Row
variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {x y : V}
def seedList (n : ℕ) : List Flow.Edge := List.replicate (n*2) (two N N,1/(n:ℝ))
abbrev Spoke (n : ℕ) := Fin n × Fin 2

def seedBatch (a : Fin n → V) : Batch V :=
  ⟨Fin n,inferInstance,fun _ => .inl 0,fun j => [a j],fun _ => 1/(n:ℝ)⟩

theorem seed_load {a : Fin n → V} (ha : Function.Injective a) (j : Fin n) :
    through (seedBatch a).mid (seedBatch a).w (a j) = 1/(n:ℝ) := by
  simp [through,seedBatch,List.count_cons,ha.eq_iff,mul_ite]

theorem seed_support [NeZero n] (a : Fin n → V) :
    support (seedBatch a).mid (seedBatch a).w = univ.image a := by
  ext i
  rw [mem_support]
  simp [seedBatch,eq_comm,NeZero.pos n]

omit [DecidableEq V] in
theorem seed_mass [NeZero n] (a : Fin n → V) : ∑ k, (seedBatch a).w k = 1 := by
  change (∑ _ : Fin n, (1:ℝ)/(n:ℝ)) = 1
  simp [NeZero.ne n]

def number (A : Finset (Spoke n)) := Fintype.equivFin ↥A

def read (A : Finset (Spoke n)) (i : (Spoke n)) : Option (Fin (Fintype.card ↥A)) :=
  if h : i ∈ A then some (number A ⟨i,h⟩) else none

theorem read_iff (A : Finset (Spoke n)) (i : (Spoke n)) (e : Fin (Fintype.card ↥A)) :
    read A i = some e ↔ i = ((number A).symm e).val := by
  by_cases h : i ∈ A
  · rw [read,dif_pos h,Option.some.injEq,← (number A).symm.injective.eq_iff,
      Equiv.symm_apply_apply, ← Subtype.val_inj]
  · rw [read,dif_neg h]
    simp [show i ≠ ((number A).symm e).val from
      fun he => h (he.symm ▸ ((number A).symm e).property)]

def schedule (a : Fin n → V) (A : Finset (Spoke n)) (d : (Spoke n) → Fin 4 → V) :
    Schedule (seedBatch a) where
  n := Fintype.card ↥A
  read := fun j k => read A (j,k)
  row := fun _ => two N N
  dst := fun e => d ((number A).symm e).val

variable {a : Fin n → V} {A : Finset (Spoke n)} {d : (Spoke n) → Fin 4 → V}

omit [DecidableEq V] in
theorem bill (e : Fin (Fintype.card ↥A)) :
    (schedule a A d).bill e = (two N N,1/(n:ℝ)) := by
  refine Prod.ext rfl ?_
  change (∑ j : Fin n, ∑ k : Fin 2, if read A (j,k) = some e then (1:ℝ)/(n:ℝ) else 0) = 1/(n:ℝ)
  rw [← Fintype.sum_prod_type (fun i : (Spoke n) => if read A i = some e then (1:ℝ)/(n:ℝ) else 0)]
  simp [read_iff]

omit [DecidableEq V] in
theorem bills (a : Fin n → V) (A : Finset (Spoke n)) (d : (Spoke n) → Fin 4 → V) :
    (schedule a A d).bills.Subperm (seedList n) := by
  apply List.Sublist.subperm
  unfold seedList Schedule.bills
  apply List.sublist_replicate_iff.mpr
  refine ⟨Fintype.card ↥A,?_,List.eq_replicate_iff.mpr ⟨?_,?_⟩⟩
  · simpa [Spoke] using card_le_univ A
  · simp [schedule]
  · intro b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    exact bill e

def left (x : V) (a : Fin n → V) (i : (Spoke n)) := if i.2 = 0 then x else a i.1
def right (y : V) (a : Fin n → V) (i : (Spoke n)) := if i.2 = 0 then a i.1 else y

structure Layout (D : Ball.Complex V) (x y : V) (a : Fin n → V) (A : Finset (Spoke n))
    (d : (Spoke n) → Fin 4 → V) : Prop where
  fixed : ∀ i ∉ A, rim D (left x a i) (right y a i)
  split : ∀ i ∈ A, inner D (left x a i) (right y a i) ∧
    ∀ k, face D (left x a i) (right y a i) (d i k)
  fresh : ∀ i ∈ A, ∀ k j, d i k ≠ a j
  shared : ∀ i ∈ A, ∀ j ∈ A, ∀ k l, (i,k) ≠ (j,l) → d i k = d j l →
    (k = 2 ∨ k = 3) ∧ ∀ u ∈ A, ∀ m, d u m = d i k → (u,m) = (i,k) ∨ (u,m) = (j,l)

variable (h : Layout D x y a A d)

include h in
theorem Layout.isFresh [NeZero n] : (schedule a A d).Fresh := by
  intro e k hi
  rw [seed_support] at hi
  obtain ⟨j,_,he⟩ := mem_image.mp hi
  exact h.fresh _ ((number A).symm e).property k j he.symm

omit [DecidableEq V] in
include h in
theorem Layout.binary : (schedule a A d).Binary := by
  apply Schedule.binary_nn (fun _ => rfl)
  let f : (schedule a A d).Port → (Spoke n) × Fin 4 := fun p => (((number A).symm p.1).val,p.2)
  have hi : Function.Injective f := by
    intro p q he
    exact Prod.ext ((number A).symm.injective (Subtype.ext (congrArg Prod.fst he)))
      (congrArg (fun z : (Spoke n) × Fin 4 => z.2) he)
  intro p q hn he
  have hh := h.shared _ ((number A).symm p.1).property _ ((number A).symm q.1).property
    p.2 q.2 (hi.ne hn) he
  exact ⟨hh.1,fun z hz => (hh.2 _ ((number A).symm z.1).property z.2 hz).imp
    (fun h => hi h) (fun h => hi h)⟩


end CFMPA.Quant.Star
