import Lean_Code.Foundations.Flow.SuccessorMass
import Lean_Code.Foundations.Flow.BilledLayers

/-! Recover the two possible physical loads (single and merged).
    A distinct slot of the billed list pays for each active successor.
    Entries with frozen endpoints need no slot. -/
namespace CFMP7.Flow.Schedule
open Finset
noncomputable section

variable {V : Type} {B : Batch V} {s : Schedule B} {n : ℕ}

private theorem subperm_slots {α : Type} {l : List α} (g : Fin n → α)
    (j : Fin n → Fin l.length) (hj : Function.Injective j) (hg : ∀ b, g b = l.get (j b)) :
    ((univ : Finset (Fin n)).toList.map g).Subperm l := by
  let a := (univ : Finset (Fin n)).toList.map j
  have ha : a.Nodup := (nodup_toList _).map hj
  have hs : a ⊆ List.ofFn (id : Fin l.length → Fin l.length) := by
    intro b _
    exact List.mem_ofFn.mpr ⟨b,rfl⟩
  obtain ⟨t,ht,hu⟩ := ha.subperm hs
  have hp := ht.map l.get
  have hq := hu.map l.get
  rw [List.map_ofFn,Function.comp_id,List.ofFn_get] at hq
  rw [show g = l.get ∘ j from funext hg,← List.map_map]
  exact ⟨_,hp,hq⟩

namespace Successors
variable (u : s.Successors n)

def funds (b : Fin n) (p : s.Port) :=
  u.toEdge p.1 p.2 false = some b ∨ u.toEdge p.1 p.2 true = some b

def separated := ∀ p : s.Port, ∀ b : Fin n,
  u.toEdge p.1 p.2 false = some b → u.toEdge p.1 p.2 true ≠ some b

def donors (b : Fin n) : Finset s.Port :=
  univ.filter (fun p => u.toEdge p.1 p.2 false = some b ∨ u.toEdge p.1 p.2 true = some b)

variable {u}

theorem separated.received (h : u.separated) (b : Fin n) :
    edgeMass s.next.mid s.next.w u.read b =
      ∑ p ∈ u.donors b, value (s.inlet p) := by
  rw [u.mass,donors,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h0 : u.toEdge p.1 p.2 false = some b
  · simp [both,indicator,h0,h p b h0]
  by_cases h1 : u.toEdge p.1 p.2 true = some b <;> simp [both,indicator,h0,h1]

theorem separated.single (h : u.separated) (b : Fin n) (p : s.Port)
    (hp : ∀ z, u.funds b z ↔ z = p) :
    edgeMass s.next.mid s.next.w u.read b = value (s.inlet p) := by
  have he : u.donors b = {p} := by
    ext z
    rw [donors,mem_filter,mem_singleton,and_iff_right (mem_univ _)]
    exact hp z
  rw [h.received,he,sum_singleton]

theorem separated.merged (h : u.separated) (b : Fin n) (p q : s.Port) (hne : p ≠ q)
    (hp : ∀ z, u.funds b z ↔ z = p ∨ z = q) :
    edgeMass s.next.mid s.next.w u.read b = value (s.inlet p) + value (s.inlet q) := by
  have he : u.donors b = {p,q} := by
    ext z
    rw [donors,mem_filter,mem_insert,mem_singleton,and_iff_right (mem_univ _)]
    exact hp z
  rw [h.received,he,sum_insert (by simpa using hne),sum_singleton]

/-- The allocated label must carry the correct tariff. Its amount is
    compared with old outlet payments, not with new branch weights. -/
def covers (u : s.Successors n) (row : Fin n → Row) (b : Fin n) (ticket : Edge) : Prop :=
  ticket.1 = row b ∧
  ((∃ p : s.Port, (∀ z, u.funds b z ↔ z = p) ∧ ticket.2 = value (s.inlet p)) ∨
    (∃ p q : s.Port, p ≠ q ∧ (∀ z, u.funds b z ↔ z = p ∨ z = q) ∧
      ticket.2 = value (s.inlet p) + value (s.inlet q)))

theorem separated.bills (h : u.separated) {row : Fin n → Row} (dst : Fin n → Fin 4 → V)
    {l : List Edge} {slot : Fin n → Fin l.length} (hj : Function.Injective slot)
    (hc : ∀ b, u.covers row b (l.get (slot b))) :
    (u.next row dst).bills.Subperm l := by
  refine subperm_slots _ slot hj ?_
  intro b
  obtain ⟨hr,hw⟩ := hc b
  refine Prod.ext hr.symm ?_
  change edgeMass s.next.mid s.next.w u.read b = _
  rcases hw with ⟨p,hp,he⟩ | ⟨p,q,hne,hpq,he⟩
  · exact (h.single b p hp).trans he.symm
  · exact (h.merged b p q hne hpq).trans he.symm

end Successors
end
end CFMP7.Flow.Schedule
