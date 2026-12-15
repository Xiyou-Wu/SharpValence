import Lean_Code.Foundations.Shared.Edges
import Lean_Code.Foundations.Combinatorics.Examples

/-! R1 lines 31–37, 612–619. Convert the unoriented, marked quotient
into the oriented flag walk without losing occurrences. -/
noncomputable section
namespace CFMP7.Combinatorics
open Spec
open scoped Classical

variable {T : Type}

structure Relabel (P Q : Realization.Pairing T) where
  σ : T → Equiv.Perm (Fin 4)
  same : ∀ t i, Q.mate t (σ t i) = P.mate t i ∧
    ∀ j, Q.label t (σ t i) (σ t j) = σ (P.mate t i) (P.label t i j)

namespace Relabel
variable {P Q : Realization.Pairing T} (r : Relabel P Q)

def symm : Relabel Q P where
  σ t := (r.σ t).symm
  same t i := by
    obtain ⟨i,rfl⟩ := (r.σ t).surjective i
    rw [Equiv.symm_apply_apply, (r.same t i).1]
    refine ⟨rfl, fun j => ?_⟩
    obtain ⟨j,rfl⟩ := (r.σ t).surjective j
    rw [Equiv.symm_apply_apply, (r.same t i).2, Equiv.symm_apply_apply]

def slot (s : SlotAt T) : SlotAt T :=
  (s.1, Glue.index (r.σ s.1 (Slot.endpoints s.2).1) (r.σ s.1 (Slot.endpoints s.2).2))

theorem slot_index (t : T) (j k : Fin 4) (ne : j ≠ k) :
    r.slot (t,Glue.index j k) = (t,Glue.index (r.σ t j) (r.σ t k)) := by
  have H : ∀ i j : Fin 4, i ≠ j →
      Slot.endpoints (Glue.index i j) = (i,j) ∨ Slot.endpoints (Glue.index i j) = (j,i) :=
    by decide
  unfold slot
  dsimp only
  rcases H j k ne with e|e
  · rw [e]
  · rw [e, Glue.index_symm (r.σ t j)]

theorem slot_left (s : SlotAt T) : r.symm.slot (r.slot s) = s := by
  obtain ⟨t,i⟩ := s
  have H : ∀ i, (Slot.endpoints i).1 ≠ (Slot.endpoints i).2 ∧
      Glue.index (Slot.endpoints i).1 (Slot.endpoints i).2 = i := by decide
  unfold slot
  change r.symm.slot (t, Glue.index (r.σ t _) (r.σ t _)) = _
  rw [slot_index _ _ _ _ ((r.σ t).injective.ne (H i).1)]
  simp [symm, (H i).2]

def slotsEquiv : SlotAt T ≃ SlotAt T where
  toFun := r.slot
  invFun := r.symm.slot
  left_inv := r.slot_left
  right_inv := r.symm.slot_left

def project : Edge P → Edge Q := Quot.lift (fun s => read Q (r.slot s)) (by
  rintro _ _ ⟨t,i,j,k,ji,ki,jk⟩
  dsimp only
  rw [r.slot_index t j k jk, r.slot_index _ _ _ ((P.label t i).injective.ne jk)]
  have h := (edgeMap Q).across t (r.σ t i) (r.σ t j) (r.σ t k)
    ((r.σ t).injective.ne ji) ((r.σ t).injective.ne ki) ((r.σ t).injective.ne jk)
  rw [(r.same t i).1, (r.same t i).2, (r.same t i).2] at h
  exact h)

theorem project_read (s : SlotAt T) : r.project (read P s) = read Q (r.slot s) := rfl

theorem project_left (x : Edge P) : r.symm.project (r.project x) = x := by
  obtain ⟨s,rfl⟩ := onto P x
  rw [project_read, project_read, slot_left]

def equiv : Edge P ≃ Edge Q where
  toFun := r.project
  invFun := r.symm.project
  left_inv := r.project_left
  right_inv := r.symm.project_left

theorem slots_eq [Fintype T] (x : Edge P) :
    slots Q (r.equiv x) = (slots P x).map r.slotsEquiv.toEmbedding := by
    ext s
    obtain ⟨s,rfl⟩ := r.slotsEquiv.surjective s
    rw [← Equiv.toEmbedding_apply r.slotsEquiv, Finset.mem_map']
    simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and]
    change r.equiv (read P s) = r.equiv x ↔ read P s = x
    exact r.equiv.injective.eq_iff

theorem degree_eq [Fintype T] (x : Edge P) : degree Q (r.equiv x) = degree P x := by
  unfold degree
  rw [r.slots_eq, Finset.card_map]

end Relabel

namespace Oriented
open Flags
variable (Q : Flags.Pairing T)

def fromSlot : Spec.Edge (Glue.pairing Q) → Flags.Edge Q :=
  Quot.lift (fun s => edge Q (mark s)) (by
    rintro _ _ ⟨t,i,j,k,ji,ki,jk⟩
    exact (Glue.edgeMap (edge_connected Q)).across t i j k ji ki jk)

def onFlag (z : Flag T) := read (Glue.pairing Q) (position z)

theorem on_G (z : Flag T) : onFlag Q (G Q z) = onFlag Q z := by
  obtain ⟨⟨t,i⟩,j⟩ := z
  let f : Flags.Face T := (t,i)
  have H : ∀ i j, vertex (i,j) ≠ i ∧ vertex (i,next j) ≠ i ∧
      vertex (i,j) ≠ vertex (i,next j) := by decide
  have h := (edgeMap (Glue.pairing Q)).across t i (vertex (i,j)) (vertex (i,next j))
    (H i j).1 (H i j).2.1 (H i j).2.2
  change read _ (t, Glue.index (vertex (i,j)) (vertex (turn (i,j)))) =
    read _ ((Q.mate f).1,Glue.index (Glue.transport Q f (vertex (f.2,j)))
      (Glue.transport Q f (vertex (f.2,next j)))) at h
  rw [Glue.index_vertex, Glue.transport_vertex, Glue.transport_vertex, Glue.index_symm] at h
  have e := (G_ends Q (f,j)).2
  change next (Q.perm f (next j)) = Q.perm f j at e
  rw [← e] at h
  exact ((congrArg (fun k => read (Glue.pairing Q) ((Q.mate f).1,k))
    (Glue.index_vertex ((Q.mate f).2,Q.perm f (next j)))).symm.trans h.symm)

def fromFlag : Flags.Edge Q → Spec.Edge (Glue.pairing Q) :=
  Quotient.lift (onFlag Q) (by
    intro x y h
    change Linked Q x y at h
    induction h with
    | start => rfl
    | flip _ ih => exact ih.trans (congrArg (read _) (position_B _).symm)
    | cross _ ih => exact ih.trans (on_G Q _).symm)

def equiv : Spec.Edge (Glue.pairing Q) ≃ Flags.Edge Q where
  toFun := fromSlot Q
  invFun := fromFlag Q
  left_inv x := by
    obtain ⟨s,rfl⟩ := onto _ x
    exact congrArg (read _) (position_mark s)
  right_inv x := by
    obtain ⟨z,rfl⟩ := edge_onto Q x
    change edge Q (mark (position z)) = edge Q z
    rcases mark_position z with h|h
    · rw [h]
    · rw [h,(edge_connected Q).b]

theorem slots_eq [Fintype T] (x : Spec.Edge (Glue.pairing Q)) :
    slots (Glue.pairing Q) x = fiber (edge Q) (equiv Q x) := by
  ext s
  simp only [slots, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((equiv Q).injective.eq_iff (a := read _ s) (b := x)).symm

theorem degree_eq [Fintype T] (x : Spec.Edge (Glue.pairing Q)) :
    Spec.degree (Glue.pairing Q) x = Flags.degree (edge Q) (equiv Q x) :=
  congrArg Finset.card (slots_eq Q x)

end Oriented

theorem orientation_transport [Fintype T] (P : Realization.Pairing T) (o : Orientable P) :
    ∃ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
      ∀ x, degree P x = Flags.degree (Flags.edge Q) (Oriented.equiv Q (r.equiv x)) := by
  obtain ⟨Q,σ,h⟩ := o
  let r : Relabel P (Glue.pairing Q) := ⟨σ,h⟩
  exact ⟨Q,r, fun x => (r.degree_eq x).symm.trans (Oriented.degree_eq Q _)⟩

theorem self_accepted : Seven (Glue.pairing Example.selfPair) := by
  intro x
  rw [Oriented.degree_eq, Example.self_twelve]
  decide

theorem six_rejected : ¬ Seven (Glue.pairing Example.sixPair) := by
  intro h
  have t := h (read _ (false,0))
  rw [Oriented.degree_eq, Example.all_six] at t
  omega



namespace Relabel
open Flags Links

variable {P : Realization.Pairing T} {Q : Flags.Pairing T} (r : Relabel P (Glue.pairing Q))

/-- The order on the original positions induced by any lift of a starting flag. -/
def visit (h : Flag T) (i : ℕ) :=
  r.symm.slot (position (walk B (G Q) h i))

theorem ring [Fintype T] (x : Spec.Edge P) (h : Flag T)
    (hx : edge Q h = Oriented.equiv Q (r.equiv x)) (θ : SlotAt T → ℝ) :
    Spec.degree P x = period Q h ∧ walk B (G Q) h (Spec.degree P x) = h ∧
    (∑ s ∈ slots P x, θ s) = ∑ i ∈ Finset.range (Spec.degree P x), θ (r.visit h i) := by
  have hd : Spec.degree P x = Flags.degree (edge Q) (edge Q h) := by
    rw [hx, ← Oriented.degree_eq, r.degree_eq]
  rw [hd]
  refine ⟨degree_eq_period Q _ (edge_connected Q) h, walk_closed Q _ (edge_connected Q) h, ?_⟩
  let a := fun z : Flag T => θ (r.symm.slot (position z))
  have hb (z : Flag T) : a (B z) = a z := by simp only [a,position_B]
  change _ = ∑ i ∈ _, a (walk B (G Q) h i)
  rw [← total_eq_walk Q _ (edge_connected Q) a hb h]
  unfold total
  rw [hx, ← Oriented.slots_eq, r.slots_eq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s _
  change θ s = θ (r.symm.slot (position (mark (r.slot s))))
  rw [position_mark, r.slot_left]

theorem ring_exists [Fintype T] (x : Spec.Edge P) :
    ∃ h : Flag T, edge Q h = Oriented.equiv Q (r.equiv x) ∧
      ∀ θ : SlotAt T → ℝ,
      (∑ s ∈ slots P x, θ s) = ∑ i ∈ Finset.range (Spec.degree P x), θ (r.visit h i) := by
  obtain ⟨h,hx⟩ := edge_onto Q (Oriented.equiv Q (r.equiv x))
  exact ⟨h,hx,fun θ => (r.ring x h hx θ).2.2⟩

end Relabel
end CFMP7.Combinatorics
