import Lean_Code.Foundations.Flow.LocalCharges

/-! Any subset of the four waists, including none, may be active.
    If the spokes are already on the rim, the first round has a
    direct construction with no aggregate ledger hypotheses. -/
namespace CFMP7.Flow
open Finset Ball Annulus
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V} {f : Split V}

theorem init_of_terminal {b c : Fin 4 → Bool} {s : Schedule (first D v f)}
    (r : s.Reads D (fun k => Ball.ends v ((first D v f).tag k)))
    (hf : s.Fresh) (ho : s.Avoids v f) (hc : Nonempty (s.Charges (doubleSeed b c)))
    (hz : Frozen D v s.next) :
    ∃ P : Batch V → List Edge → Prop,
      P (first D v f) (doubleSeed b c) ∧ Advances D v f P := by
  let P := fun (B : Batch V) (es : List Edge) =>
    (B = first D v f ∧ es = doubleSeed b c) ∨ Frozen D v B
  refine ⟨P,.inl ⟨rfl,rfl⟩,advances_of_charges ?_⟩
  intro B es _ hp hn
  obtain ⟨rfl,rfl⟩ := Or.resolve_right hp hn
  exact ⟨s,hc.some,r,hf,ho,.inr hz⟩

namespace Waists

def Live (D : Ball.Complex V) (v : Tet V) := {i : Fin 4 // active D v i = true}

instance (D : Ball.Complex V) (v : Tet V) : Fintype (Live D v) :=
  inferInstanceAs (Fintype {i : Fin 4 // active D v i = true})

def number (D : Ball.Complex V) (v : Tet V) := Fintype.equivFin (Live D v)

def index (D : Ball.Complex V) (v : Tet V) (i : Fin 4) :=
  if h : active D v i = true then some (number D v ⟨i,h⟩) else none

omit [DecidableEq V] in
theorem index_iff (i : Fin 4) (e : Fin (Fintype.card (Live D v))) :
    index D v i = some e ↔ i = ((number D v).symm e).val := by
  by_cases h : active D v i = true
  · rw [index,dif_pos h,Option.some.injEq,← (number D v).symm.injective.eq_iff,
      Equiv.symm_apply_apply,← Subtype.val_inj]
  · rw [index,dif_neg h]
    simp [show i ≠ ((number D v).symm e).val from
      fun he => h (he.symm ▸ ((number D v).symm e).property)]

def schedule (D : Ball.Complex V) (v : Tet V) (f : Split V) (z : Fin 4 → V) :
    Schedule (first D v f) where
  n := Fintype.card (Live D v)
  read
    | .inl _, _ => none
    | .inr (.inl _), _ => none
    | .inr (.inr i), _ => index D v i
  row := fun _ => .waist
  dst := fun e _ => z ((number D v).symm e).val

variable {z : Fin 4 → V}

omit [DecidableEq V] in
theorem bill (e : Fin (Fintype.card (Live D v))) :
    (schedule D v f z).bill e = (.waist,1/8) := by
  refine Prod.ext rfl ?_
  have h := ((number D v).symm e).property
  simp [Schedule.bill,edgeMass,Fintype.sum_sum_type,first,seed,schedule,index_iff,base,h]

omit [DecidableEq V] in
theorem bills (D : Ball.Complex V) (v : Tet V) (f : Split V) (z : Fin 4 → V)
    (b c : Fin 4 → Bool) : (schedule D v f z).bills.Subperm (doubleSeed b c) := by
  apply List.Sublist.subperm
  refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
  apply List.sublist_replicate_iff.mpr
  refine ⟨Fintype.card (Live D v),?_,List.eq_replicate_iff.mpr ⟨?_,?_⟩⟩
  · simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : Live D v => i.val) Subtype.val_injective
  · simp [Schedule.bills,schedule]
  · intro l hl
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hl
    exact bill (D := D) (v := v) (f := f) (z := z) e

structure Tips (D : Ball.Complex V) (v : Tet V) (f : Split V) (z : Fin 4 → V) : Prop where
  injective : ∀ i j : Live D v, z i.val = z j.val → i = j
  free : ∀ i : Live D v, z i.val ∉ Set.range v ∧ z i.val ∉ old f
  face : ∀ i : Live D v, Ball.face D (waist v i.val).1 (waist v i.val).2 (z i.val)

variable (h : Tips D v f z) (hs : BoundarySpokes D v f)

include h hs in
theorem Tips.reads : (schedule D v f z).Reads D
    (fun k => Ball.ends v ((first D v f).tag k)) := by
  rintro (j | (j | j)) hp
  · exact hs.x j
  · exact hs.y j
  · change 0 < (if active D v j then (1:ℝ)/8 else 0) at hp
    have hj : active D v j = true := by
      by_contra hn
      simp [hn] at hp
    have hi : inner D (waist v j).1 (waist v j).2 := by simpa [active] using hj
    change (schedule D v f z).Along D (waist v j).2 (waist v j).1 [] (fun _ => index D v j)
    simp [Schedule.Along,index,hj,hi,schedule]
    exact h.face ⟨j,hj⟩

include h in
theorem Tips.avoids : (schedule D v f z).Avoids v f :=
  fun e _ => h.free ((number D v).symm e)

include h in
theorem Tips.fresh : (schedule D v f z).Fresh := by
  intro e k hi
  have he := seed_support D v f
  exact (h.avoids e k).2 ((sdiff_eq_empty_iff_subset.mp he) hi)

omit [DecidableEq V] in
private theorem at_zero (p : (schedule D v f z).Port)
    (hp : value ((schedule D v f z).inlet p) ≠ 0) : p.2 = 0 := by
  obtain ⟨e,k⟩ := p
  fin_cases k <;> simp [value,Schedule.inlet,Schedule.bill,schedule,fraction,cost] at hp ⊢

include h in
theorem Tips.binary : (schedule D v f z).Binary := by
  intro i p q hp hq hn
  apply False.elim
  apply hn
  refine Prod.ext ?_ ((at_zero p hp.2).trans (at_zero q hq.2).symm)
  exact (number D v).symm.injective (h.injective _ _ (hp.1.trans hq.1.symm))

def closes (D : Ball.Complex V) (v : Tet V) (z : Fin 4 → V) :=
  ∀ i : Live D v, rim D (waist v i.val).1 (z i.val) ∧ rim D (z i.val) (waist v i.val).2

omit [DecidableEq V] in
include hs in
theorem stopped (hc : closes D v z) : Frozen D v (schedule D v f z).next := by
  rintro ⟨j | (j | j), p⟩ hp
  · change [v 0,f.x j,v 1].IsChain (rim D)
    simpa using hs.x j
  · change [v 2,f.y j,v 3].IsChain (rim D)
    simpa using hs.y j
  · have hj : active D v j = true := by
      by_contra hn
      simp [Schedule.next,expand,newWeight,branchMass,first,base,hn] at hp
    simpa [Schedule.next,expand,newMid,Schedule.plan,sharedPlan,first,seed,schedule,index,
      hj,Gap.insert,insertAtGaps,route,Ball.ends] using hc ⟨j,hj⟩

include h hs in
theorem Tips.layers (hc : closes D v z) :
    ∃ P : Batch V → List Edge → Prop, P (first D v f) (doubleSeed (active D v) (active D v)) ∧
      Advances D v f P :=
  init_of_terminal (h.reads hs) h.fresh h.avoids (h.binary.charges (bills _ _ _ _ _ _))
    (stopped hs hc)

include h hs in
theorem Tips.run [Fintype V] (seed : SeedOK D v f) (hc : closes D v z) :
    Ball.Run D v := by
  obtain ⟨_,hi,step⟩ := h.layers hs hc
  exact run_of_layers seed hi step

end Waists
end
end CFMP7.Flow
