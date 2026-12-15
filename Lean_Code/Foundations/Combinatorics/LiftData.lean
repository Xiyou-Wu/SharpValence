import Lean_Code.Foundations.Combinatorics.Cover
import Lean_Code.Foundations.Combinatorics.Orient
import Lean_Code.Foundations.Assembly.Lifts

/-! R1 §§6–7. Manufacture the assembly data using actual marked flags.
The order is a full traversal of the base edge, beginning at an arbitrary
flag over the supplied lifted edge. Different flags fixedLabel the same base
tetrahedron are never identified merely because their block labels agree. -/
noncomputable section
namespace CFMP7.Combinatorics.Marking
open Flags Links
open scoped Classical

variable {T U Γ : Type} {P : Realization.Pairing T} {Q : Pairing T} {R : Pairing U}
    (m : Marking R Q) (r : Relabel P (Glue.pairing Q))

theorem mark_edge (z : Flag U) : edge R (mark (position z)) = edge R z := by
  rcases mark_position z with hz|hz
  · rw [hz]
  · rw [hz,(edge_connected R).b]

def baseEquiv (r : Relabel P (Glue.pairing Q)) : Spec.Edge P ≃ Edge Q :=
  r.equiv.trans (Oriented.equiv Q)

def down (m : Marking R Q) (r : Relabel P (Glue.pairing Q)) (e : Edge R) :=
  (baseEquiv r).symm (m.projEdge e)

theorem down_onto (onto : Function.Surjective m.label) :
    Function.Surjective (m.down r) :=
  (baseEquiv r).symm.surjective.comp (m.proj_onto onto)

def slot (m : Marking R Q) (r : Relabel P (Glue.pairing Q)) (u : U) (i : Fin 6) : Edge R :=
  edge R (mark (u, (r.slot (m.label u,i)).2))

theorem reads (u : U) (i : Fin 6) :
    m.down r (m.slot r u i) = Spec.read P (m.label u,i) := by
  apply (baseEquiv r).injective
  unfold down
  rw [Equiv.apply_symm_apply]
  rfl

theorem slot_pos (z : Flag U) :
    m.slot r z.1.1 (r.symm.slot (position (m.flag z))).2 = edge R z := by
  unfold slot
  change edge R (mark (z.1.1, (r.slot (r.symm.slot (position (m.flag z)))).2)) = _
  rw [show r.slot (r.symm.slot (position (m.flag z))) = position (m.flag z) from
    r.slotsEquiv.apply_symm_apply _]
  exact mark_edge z

variable (act : Γ → Marking R R)

theorem deck (fixedLabel : ∀ g u, m.label ((act g).label u) = m.label u)
    (g : Γ) (e : Edge R) : m.down r ((act g).projEdge e) = m.down r e := by
  obtain ⟨z,rfl⟩ := edge_onto R e
  unfold down
  rw [proj_edge, proj_edge, proj_edge]
  have h : m.flag ((act g).flag z) = m.flag z := Prod.ext (Prod.ext (fixedLabel g z.1.1) rfl) rfl
  rw [h]

theorem trans (transitive : ∀ u v, m.label u = m.label v → ∃ g, (act g).label u = v)
    (e f : Edge R) (h : m.down r e = m.down r f) : ∃ g, (act g).projEdge e = f := by
  obtain ⟨z,rfl⟩ := edge_onto R e
  obtain ⟨w,hw,eq⟩ := m.lift_exists (x := f) (m.flag z) ((baseEquiv r).symm.injective h)
  obtain ⟨g,hg⟩ := transitive z.1.1 w.1.1 (congrArg (fun z : Flag T => z.1.1) eq.symm)
  have he : (act g).flag z = w :=
    Prod.ext (Prod.ext hg (congrArg (fun z : Flag T => z.1.2) eq.symm))
      (congrArg (fun z : Flag T => z.2) eq.symm)
  exact ⟨g, (congrArg (edge R) he).trans hw⟩

variable [Fintype T]

def start (e : Edge R) : Flag U := (edge_onto R e).choose

theorem start_edge (e : Edge R) : edge R (start e) = e := (edge_onto R e).choose_spec

theorem full_period (e : Edge R) :
    Spec.degree P (m.down r e) = period Q (m.flag (start e)) := by
  have hx : edge Q (m.flag (start e)) = baseEquiv r (m.down r e) := by
    unfold down
    rw [Equiv.apply_symm_apply, ← proj_edge, start_edge]
  exact (r.ring _ _ hx (fun _ => 0)).1

def upper (e : Edge R) (i : ℕ) := walk B (G R) (start e) i

theorem upper_edge (e : Edge R) (i : ℕ) : edge R (upper e i) = e :=
  (walk_constant B (G R) (edge R) (edge_connected R).b (edge_connected R).g
    (start e) i).trans (start_edge e)

theorem upper_closed (hc : m.Unbranched) (e : Edge R) :
    upper e (Spec.degree P (m.down r e)) = start e := by
  rw [m.full_period]
  exact m.close_period hc (start e)

def atPos (e : Edge R) (i : Fin (Spec.degree P (m.down r e))) :
    ↥(Spec.slots P (m.down r e)) := by
  let z := upper e i
  let s := r.symm.slot (position (m.flag z))
  refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have he : m.slot r z.1.1 s.2 = e := (m.slot_pos r z).trans (upper_edge e i)
  exact (m.reads r z.1.1 s.2).symm.trans (congrArg (m.down r) he)

theorem atPos_inj (e : Edge R) : Function.Injective (m.atPos r e) := by
  intro i j h
  have eq := r.slotsEquiv.symm.injective (congrArg Subtype.val h)
  change position (m.flag (walk B (G R) (start e) i)) =
    position (m.flag (walk B (G R) (start e) j)) at eq
  rw [flag_walk, flag_walk] at eq
  apply Fin.ext
  apply walk_inj Q (m.flag (start e)) _ _ eq
  · exact Finset.mem_range.mpr (i.isLt.trans_eq (m.full_period r e))
  · exact Finset.mem_range.mpr (j.isLt.trans_eq (m.full_period r e))

def order (e : Edge R) : Fin (Spec.degree P (m.down r e)) ≃ ↥(Spec.slots P (m.down r e)) :=
  Equiv.ofBijective (m.atPos r e)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨m.atPos_inj r e, by simp only [Fintype.card_fin,Fintype.card_coe]; rfl⟩)

/-- Block transitivity is sufficient. Edge transitivity and all the
occurrence data used by the limit and descent lemmas are derived. -/
def lifts (onto : Function.Surjective m.label)
    (fixedLabel : ∀ g u, m.label ((act g).label u) = m.label u)
    (transitive : ∀ u v, m.label u = m.label v → ∃ g, (act g).label u = v) :
    Assembly.Lifts P U (Edge R) Γ where
  block := m.label
  blockOnto := onto
  proj := m.down r
  onto := m.down_onto r onto
  slot := m.slot r
  reads := m.reads r
  order := m.order r
  visit e i := (upper e i).1.1
  label _ _ := rfl
  axial e i := (m.slot_pos r (upper e i)).trans (upper_edge e i)
  act g := (act g).projEdge
  deck := m.deck r act fixedLabel
  trans := m.trans r act transitive

theorem countable_edges [Countable U] (R : Pairing U) : Countable (Edge R) :=
  (edge_onto R).countable

end CFMP7.Combinatorics.Marking


