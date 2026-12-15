import Lean_Code.Proofs.Sharp.DetFace

/-! R2 §7. A single cyclic order on the whole lifted edge. The choice
of orientation is made once at the initial flag, then propagated across
all marked face gluings. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMP7.Assembly CFMPA.Descent.Actual CFMPA.Quant.Axis
open scoped Classical

variable {T : Type} {P : Pairing T} {Q : Flags.Pairing T}
  (r : Relabel P (Glue.pairing Q)) (e : E Q)

def ringCell (i : ℕ) : Members Q (component e) :=
  ⟨(Marking.upper e i).1.1,(idx_edge (Marking.upper e i)).symm.trans
    (congrArg component (Marking.upper_edge e i))⟩

def ringOrder (i : ℕ) := Frame.Orbit.order r ((Component.mark Q).flag (Marking.upper e i))

theorem ringCell_next (i : ℕ) :
    ringCell e (i+1) = next r (ringCell e i) (ringOrder r e i 2) := by
  apply Subtype.ext
  let z := Marking.upper e i
  change ((restricted Q).mate (Flags.B z).1).1 =
    ((restricted Q).mate (z.1.1,r.σ ((Component.mark Q).label z.1.1)
     ((r.σ ((Component.mark Q).label z.1.1)).symm (Slot.order (Flags.localOf z) 2)))).1
  rw [Equiv.apply_symm_apply, ← Frame.Orbit.missed]
  rfl

theorem ringOrder_next (i : ℕ) (l : Idx) :
    ringOrder r e (i+1) l =
    P.label (base (ringCell e i)) (ringOrder r e i 2)
      (ringOrder r e i (Equiv.swap 2 3 l)) := by
  change Frame.Orbit.order r ((Component.mark Q).flag
    (Flags.G (restricted Q) (Flags.B (Marking.upper e i)))) l = _
  rw [Marking.flag_G,Marking.flag_B,Frame.Orbit.labels]
  rfl

theorem ringOrder_slot [Fintype T] (i : Fin (degree P ((Component.mark Q).down r e))) :
    Glue.index (ringOrder r e i 0) (ringOrder r e i 1) =
    ((Component.mark Q).order r e i).val.2 :=
  congrArg Prod.snd (Frame.Orbit.position_eq r ((Component.mark Q).flag (Marking.upper e i))).symm

variable {n : ↥(Labels r (component e)) → V4} {t : Members Q (component e) → Tile n}
  (hl : ∀ j, (t j).label = label r j)

def ringLabel (t : Members Q (component e) → Tile n) (i : ℕ) (l : Idx) :=
  (t (ringCell e i)).label (ringOrder r e i l)

include hl in
theorem ringLabel_next (i : ℕ) (l : Idx) (he : l ≠ 3) :
    ringLabel r e t (i+1) l = ringLabel r e t i (Equiv.swap 2 3 l) := by
  unfold ringLabel
  rw [ringCell_next, ringOrder_next]
  apply shares r hl (ringCell e i) (ringOrder r e i 2)
  exact (ringOrder r e i).injective.ne (by
    intro h
    apply he
    apply (Equiv.swap (2:Idx) 3).injective
    rw [h, Equiv.swap_apply_right])

theorem ringLabel_closed [Fintype T] (t : Members Q (component e) → Tile n) :
    ringLabel r e t (degree P ((Component.mark Q).down r e)) = ringLabel r e t 0 := by
  have H := (Component.mark Q).upper_closed r (Component.unbranched Q) e
  have he : ringCell e (degree P ((Component.mark Q).down r e)) = ringCell e 0 :=
    Subtype.ext (congrArg (fun z => z.1.1) H)
  funext l
  unfold ringLabel ringOrder
  rw [he,H]
  rfl

include hl in
theorem ringLabel_const (i : ℕ) {l : Idx} (he : l = 0 ∨ l = 1) :
    ringLabel r e t i l = ringLabel r e t 0 l := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ringLabel_next r e hl i l (by rcases he with rfl|rfl <;> decide)]
    rcases he with rfl|rfl <;> exact ih

include hl in
theorem ringDet_sign (ha : ∀ j, Ordinary (t j).A) (sep : SeparateTiles t) (i : ℕ) :
    tileDet (t (ringCell e i)) (ringOrder r e i) < 0 ↔
      tileDet (t (ringCell e 0)) (ringOrder r e 0) < 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have sp := shares r hl
    have ne := Descent.Development.other (ringCell e i) (ringOrder r e i 2) sp
    obtain ⟨c,hc,he⟩ := det_face ha sep ne (sp _ _) (ringOrder_next r e i)
    change tileDet (t (next r (ringCell e i) (ringOrder r e i 2))) _ = _ at he
    rw [ringCell_next r,he]
    exact (show c * _ < 0 ↔ _ from by simpa using
      (mul_lt_mul_iff_right₀ hc (b := tileDet (t (ringCell e i)) (ringOrder r e i)) (c := 0))).trans ih

include hl in
theorem ring_cycle [Fintype T] (ha : ∀ j, Ordinary (t j).A) (sep : SeparateTiles t) :
    let k := degree P ((Component.mark Q).down r e)
    ∃ (A B : ↥(Labels r (component e))) (C : ℕ → ↥(Labels r (component e))),
      C k = C 0 ∧ ∀ i : Fin k, ∃ a : Equiv.Perm Idx,
        Glue.index (a 0) (a 1) = ((Component.mark Q).order r e i).val.2 ∧
        tileDet (t (visit r e i)) a < 0 ∧
        (t (visit r e i)).label (a 0) = A ∧
        (t (visit r e i)).label (a 1) = B ∧
        (t (visit r e i)).label (a 2) = C i ∧
        (t (visit r e i)).label (a 3) = C (i.val+1) := by
  let v := ringLabel r e t
  let C := fun i => v i 2
  have H := congrFun (ringLabel_closed r e t) 2
  have hc (i : ℕ) : v i 3 = C (i+1) :=
    (ringLabel_next r e hl i 2 (by decide)).symm
  by_cases hn : tileDet (t (ringCell e 0)) (ringOrder r e 0) < 0
  · refine ⟨v 0 0,v 0 1,C,H,fun i => ⟨ringOrder r e i,ringOrder_slot r e i,?_,
       ringLabel_const r e hl i (Or.inl rfl),ringLabel_const r e hl i (Or.inr rfl),rfl,hc i⟩⟩
    exact (ringDet_sign r e hl ha sep i).mpr hn
  · refine ⟨v 0 1,v 0 0,C,H,fun i => ⟨(Equiv.swap 0 1).trans (ringOrder r e i),?_,?_,
       ringLabel_const r e hl i (Or.inr rfl),ringLabel_const r e hl i (Or.inl rfl),rfl,hc i⟩⟩
    · exact (Glue.index_symm _ _).trans (ringOrder_slot r e i)
    · have hp := lt_of_le_of_ne (not_lt.mp (mt (ringDet_sign r e hl ha sep i).mp hn))
        (tile_det_nonzero _ _ (ha _)).symm
      exact (det_swap_axis _ _ _ _).trans_lt (neg_neg_of_pos hp)

end CFMPA.Sharp
