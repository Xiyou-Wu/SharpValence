import Lean_Code.Proofs.Cover.Growth

/-! R2 §3 lines 361–385. Composition of the unbranched development and
the orientable cover. Every occurrence at the marked base edge has one
lift to each lifted edge, including repeated slots in a single model. -/
noncomputable section
namespace CFMPA.Cover.Layers
open CFMP7 CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Realization CFMP7.Spec
open scoped Classical
variable {T U : Type} {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  {R : Flags.Pairing U} (r : Relabel (Q P) (Glue.pairing A)) (m : Marking R A)

def edgeBelow (e : Flags.Edge R) : Spec.Edge P := proj P (m.down r e)
def upperPos (u : SlotAt U) : SlotAt (T × ℤˣ) := r.symm.slot (m.label u.1,u.2)
def slotBelow (u : SlotAt U) : SlotAt T := down (upperPos r m u)
def edgeAt (R : Flags.Pairing U) (u : SlotAt U) : Flags.Edge R := Flags.edge R (Flags.mark u)

theorem upper_read (u : SlotAt U) :
    read (Q P) (upperPos r m u) = m.down r (edgeAt R u) := by
  have H := m.reads r u.1 (upperPos r m u).2
  change m.down r (m.slot r u.1 (upperPos r m u).2) = read (Q P) (upperPos r m u) at H
  rw [← H]
  have h : Flags.position (m.flag (Flags.mark u)) = (m.label u.1,u.2) :=
    Flags.position_mark (m.label u.1,u.2)
  have he := m.slot_pos r (Flags.mark u)
  rw [h] at he
  exact congrArg (m.down r) he

theorem below_read (u : SlotAt U) :
    read P (slotBelow r m u) = edgeBelow r m (edgeAt R u) :=
  congrArg (proj P) (upper_read r m u)

theorem lift_exists (e : Flags.Edge R) (s : SlotAt T) (hs : read P s = edgeBelow r m e) :
    ∃ u, edgeAt R u = e ∧ slotBelow r m u = s := by
  obtain ⟨z,hz⟩ := lift_slot P (m.down r e) s hs
  let t : SlotAt (T × ℤˣ) := ((s.1,z),s.2)
  have he : Flags.edge A (Flags.mark (r.slot t)) = m.projEdge e := by
    change Marking.baseEquiv r (read (Q P) t) = _
    rw [show read (Q P) t = m.down r e from hz,Marking.down,Equiv.apply_symm_apply]
  obtain ⟨v,hv,eq⟩ := m.lift_exists _ he
  refine ⟨Flags.position v,(Marking.mark_edge v).trans hv,?_⟩
  have h : (m.label (Flags.position v).1,(Flags.position v).2) = r.slot t :=
    (congrArg Flags.position eq).trans (Flags.position_mark _)
  rw [slotBelow,upperPos,h,r.slot_left]
  rfl

variable [Fintype T]

theorem lift_inj (hf : NoFlip P) (hc : m.Unbranched) {u v : SlotAt U}
    (huv : edgeAt R u = edgeAt R v) (he : slotBelow r m u = slotBelow r m v) : u = v := by
  have H := down_inj P hf (show read (Q P) (upperPos r m u) = read (Q P) (upperPos r m v)
    by rw [upper_read,upper_read,huv]) he
  have eq : (m.label u.1,u.2) = (m.label v.1,v.2) := r.slotsEquiv.symm.injective H
  have h := m.lift_unique hc (z := Flags.mark v) (h := Flags.mark u) huv (congrArg Flags.mark eq)
  exact (Flags.position_mark u).symm.trans ((congrArg Flags.position h).trans (Flags.position_mark v))

theorem unique_occurrence (hf : NoFlip P) (hc : m.Unbranched)
    (e : Flags.Edge R) (s : SlotAt T) (hs : read P s = edgeBelow r m e) :
    ∃! u, edgeAt R u = e ∧ slotBelow r m u = s := by
  obtain ⟨u,hu,eq⟩ := lift_exists r m e s hs
  exact ⟨u,⟨hu,eq⟩,fun v hv => lift_inj r m hf hc (hv.1.trans hu.symm) (hv.2.trans eq.symm)⟩

def occurrenceEquiv (hf : NoFlip P) (hc : m.Unbranched) (e : Flags.Edge R) :
    {u : SlotAt U // edgeAt R u = e} ≃ ↥(slots P (edgeBelow r m e)) := by
  let f : {u : SlotAt U // edgeAt R u = e} → ↥(slots P (edgeBelow r m e)) :=
    fun u => ⟨slotBelow r m u.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (below_read r m u.val).trans (congrArg _ u.property)⟩⟩
  refine Equiv.ofBijective f ⟨fun u v h => Subtype.ext (lift_inj r m hf hc
    (u.property.trans v.property.symm) (congrArg Subtype.val h)),?_⟩
  intro s
  obtain ⟨u,hu,he⟩ := lift_exists r m e s.val (Finset.mem_filter.mp s.property).2
  exact ⟨⟨u,hu⟩,Subtype.ext he⟩

theorem around (hc : m.Unbranched) (hf : NoFlip P) (e : Flags.Edge R) :
    Marking.upper e (degree P (edgeBelow r m e)) = Marking.start e := by
  rw [edgeBelow,← degree_eq P hf]
  exact m.upper_closed r hc e

end CFMPA.Cover.Layers
