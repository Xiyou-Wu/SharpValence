import Lean_Code.Foundations.Combinatorics.Slot

/-! R1 lines 612–635. The upper block type may be infinite. A map
preserving the marked pairing is unbranched at edges precisely when the
upstairs walk closes at the base degree. These lemmas use *occurrences*
in a fixed edge fiber, even when one block or face is visited repeatedly. -/
namespace CFMP7.Combinatorics
open Flags Links

variable {U T : Type*} {Q : Pairing U} {P : Pairing T}

structure Marking (Q : Pairing U) (P : Pairing T) where
  label : U → T
  mate : ∀ f, Prod.map label id (Q.mate f) = P.mate (Prod.map label id f)
  perm : ∀ f, Q.perm f = P.perm (Prod.map label id f)

namespace Marking
variable (m : Marking Q P)

def flag (h : Flag U) : Flag T := (Prod.map m.label id h.1, h.2)

@[simp] theorem flag_B (h : Flag U) : m.flag (B h) = B (m.flag h) := rfl
@[simp] theorem flag_G (h : Flag U) : m.flag (G Q h) = G P (m.flag h) := by
  simp only [flag,G,m.mate,m.perm]

theorem flag_walk (h : Flag U) (i : ℕ) :
    m.flag (walk B (G Q) h i) = walk B (G P) (m.flag h) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk, walk, m.flag_G, m.flag_B, ih]

theorem linked {h k : Flag U} (hk : Linked Q h k) :
    Linked P (m.flag h) (m.flag k) := by
  induction hk with
  | start => exact .start
  | flip _ ih => rw [m.flag_B]; exact .flip ih
  | cross _ ih => rw [m.flag_G]; exact .cross ih

def projEdge : Edge Q → Edge P :=
  Quotient.lift (fun h => edge P (m.flag h))
    (fun _ _ h => Quotient.sound (m.linked h))

@[simp] theorem proj_edge (h : Flag U) :
    m.projEdge (edge Q h) = edge P (m.flag h) := rfl

theorem proj_onto (onto : Function.Surjective m.label) : Function.Surjective m.projEdge := by
  intro x
  obtain ⟨⟨⟨b,i⟩,j⟩,rfl⟩ := edge_onto P x
  obtain ⟨u,rfl⟩ := onto b
  exact ⟨edge Q ((u,i),j),rfl⟩

theorem lift_exists {x : Edge Q} (k : Flag T) (hk : edge P k = m.projEdge x) :
    ∃ z, edge Q z = x ∧ m.flag z = k := by
  obtain ⟨h,rfl⟩ := edge_onto Q x
  have r := (edge_connected P).reach (m.flag h) k hk
  clear hk
  induction r with
  | start => exact ⟨h,rfl,rfl⟩
  | flip _ ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    exact ⟨B z, ((edge_connected Q).b z).trans hz, m.flag_B z⟩
  | cross _ ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    exact ⟨G Q z, ((edge_connected Q).g z).trans hz, m.flag_G z⟩

/-- No finiteness hypothesis on the source. It suffices that this one
link closes. -/
theorem reaches_of_closed {z h : Flag U} {d : ℕ} (pos : 0 < d)
    (close : walk B (G Q) z d = z) (r : Linked Q z h) :
    ∃ i, walk B (G Q) z i = h ∨ walk B (G Q) z i = B h := by
  have pred (i : ℕ) : ∃ j, walk B (G Q) z (j+1) = walk B (G Q) z i := by
    cases i with
    | zero =>
      refine ⟨d-1, ?_⟩
      rw [Nat.sub_add_cancel pos]
      exact close
    | succ i => exact ⟨i,rfl⟩
  induction r with
  | start => exact ⟨0,Or.inl rfl⟩
  | @flip h _ ih =>
    obtain ⟨i, e | e⟩ := ih
    · exact ⟨i, Or.inr (e.trans (B_involutive h).symm)⟩
    · exact ⟨i, Or.inl e⟩
  | @cross h _ ih =>
    obtain ⟨i, e | e⟩ := ih
    · obtain ⟨j,hj⟩ := pred i
      rw [walk, e] at hj
      have hh := congrArg B (congrArg (G Q) hj)
      rw [G_involutive Q _, B_involutive _] at hh
      exact ⟨j, Or.inr hh⟩
    · refine ⟨i+1, Or.inl ?_⟩
      rw [walk, e, B_involutive]

variable [Fintype T]

open scoped Classical in
def Unbranched : Prop :=
  ∀ h, walk B (G Q) h (degree (edge P) (edge P (m.flag h))) = h

open scoped Classical in
theorem close_period (hc : m.Unbranched) (z : Flag U) :
    walk B (G Q) z (period P (m.flag z)) = z := by
  rw [← degree_eq_period P _ (edge_connected P)]
  exact hc z

/-- Same actual flag downstairs and same lifted edge force equality, even
if the two lift candidates project into a self-paired tetrahedron. -/
theorem lift_unique (hc : m.Unbranched) {z h : Flag U}
    (e : edge Q h = edge Q z) (same : m.flag h = m.flag z) : h = z := by
  obtain ⟨i,hi|hi⟩ := reaches_of_closed (period_pos P (m.flag z)) (m.close_period hc z)
    ((edge_connected Q).reach z h e)
  · have eq := congrArg m.flag hi
    rw [m.flag_walk, same, walk_eq] at eq
    have d := (show Function.IsPeriodicPt (step P) i (m.flag z) from eq).minimalPeriod_dvd
    have t : Function.IsPeriodicPt (step Q) (period P (m.flag z)) z := by
      exact (walk_eq Q z _).symm.trans (m.close_period hc z)
    rw [← hi, walk_eq]
    exact (t.trans_dvd d).eq
  · have eq := congrArg m.flag hi
    rw [m.flag_walk, m.flag_B, same] at eq
    exact (no_reverse P i (m.flag z) eq).elim

theorem unique_flag (hc : m.Unbranched) {x : Edge Q} (k : Flag T)
    (hk : edge P k = m.projEdge x) :
    ∃! z, edge Q z = x ∧ m.flag z = k := by
  obtain ⟨z,hz,eq⟩ := m.lift_exists k hk
  exact ⟨z, ⟨hz,eq⟩, fun _ hw =>
    m.lift_unique hc (hw.1.trans hz.symm) (hw.2.trans eq.symm)⟩

/- The nonbranching hypothesis can itself be tested on incidence
injectivity. No separate surjectivity of the incident flags is needed. -/
open scoped Classical in
theorem unbranched_iff :
    m.Unbranched ↔ ∀ z h, edge Q h = edge Q z → m.flag h = m.flag z → h = z := by
  constructor
  · exact fun hc _ _ => m.lift_unique hc
  · intro inj h
    apply inj
    · exact walk_constant B (G Q) _ (edge_connected Q).b (edge_connected Q).g h _
    · rw [m.flag_walk]
      exact walk_closed P _ (edge_connected P) (m.flag h)

end Marking
end CFMP7.Combinatorics

