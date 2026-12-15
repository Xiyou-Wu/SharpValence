import Lean_Code.Interfaces.DiskCap

/-! R2 Lemma displace and Theorem turnbound. Realizing the entire
marked-flow data at every local slot. The proof of this theorem does
not invoke the upper bound obtained via finite-ball limits. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Assembly
open CFMPA.Descent CFMPA.Descent.Actual CFMPA.Cover CFMPA.Quant.Axis
open scoped unitInterval Classical
variable {T : Type} [Fintype T] [Nonempty T]

theorem actual_marked (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) :
    ∃ (Q : Flags.Pairing (T × ℤˣ)) (r : Relabel (Cover.Q P) (Glue.pairing Q)),
    ∀ b, Nonempty (Members Q b) →
      ∃ (n : ↥(Labels r b) → V4) (t : Members Q b → Tile n),
        (∀ cell, (t cell).label = label r cell) ∧
        (∀ cell i, Frame.slots (t cell).A i = cosh (L (read P ((base cell).1,i)))) ∧
        ∀ j perm, MarkedTurn r t j perm ∧ Frame.Edge.width (t j).A perm =
          dihedral P (cosh ∘ L) ((base j).1,Glue.index (perm 0) (perm 1)) := by
  obtain ⟨Q,numbering,compat⟩ := Cover.orientable P
  let r : Relabel (Cover.Q P) (Glue.pairing Q) := ⟨numbering,compat⟩
  let f := Descent.projection P (Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp h))
  obtain ⟨d,hd,dev⟩ := actual_finite r (Cover.seven P seven)
  have he : (cosh ∘ L) ∘ f.edge = cosh ∘ d :=
    closed_unique _ ((f.closed_iff (X := cosh ∘ L)).mpr g.2.1) hd.2.1
  refine ⟨Q,r,fun b hb => ?_⟩
  obtain ⟨n,t,hn,sp,labels,reads,ha,sep,_,lf,_⟩ := dev b hb
  have pp : PairedTiles t := fun j i => ⟨_,_,Development.other j i sp,sp j i⟩
  have ac := across_of_paired ha pp sep
  have readout (j : Members Q b) (i) :
      Frame.slots (t j).A i = cosh (L (read P ((base j).1,i))) :=
    (reads j i).trans (congrFun he (read (Cover.Q P) (base j,i))).symm
  obtain ⟨B,hB,H⟩ := finite_lengths (t := t) P (fun j => (base j).1) readout
  exact ⟨n,t,labels,readout,fun j perm =>
    ⟨marked_turn (Cover.seven P seven) r labels hn ha sep ac lf hB H j perm,
      Sharp.slot_read g.2.1.pos (base j).1 (readout j) perm⟩⟩

theorem marked_slot (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (u : SlotAt T) :
    ∃ (Q : Flags.Pairing (T × ℤˣ)) (r : Relabel (Cover.Q P) (Glue.pairing Q))
      (b : T × ℤˣ) (n : ↥(Labels r b) → V4) (t : Members Q b → Tile n)
      (j : Members Q b) (perm : Equiv.Perm Idx),
      (∀ cell, (t cell).label = label r cell) ∧
      (∀ cell i, Frame.slots (t cell).A i = cosh (L (read P ((base cell).1,i)))) ∧
      (base j).1 = u.1 ∧ Glue.index (perm 0) (perm 1) = u.2 ∧ MarkedTurn r t j perm ∧
      Frame.Edge.width (t j).A perm = dihedral P (cosh ∘ L) u := by
  obtain ⟨Q,r,dev⟩ := actual_marked P h seven g
  obtain ⟨k,hk⟩ := Component.onto Q (u.1,1)
  let j : Members Q (idx k) := ⟨k,rfl⟩
  obtain ⟨n,t,labels,reads,all⟩ := dev (idx k) ⟨j⟩
  let perm : Equiv.Perm Idx := Equiv.ofBijective _ (Slot.order_bijective (Flags.pick u.2))
  have eq : Glue.index (perm 0) (perm 1) = u.2 :=
    (by decide : ∀ i, Glue.index (Slot.order (Flags.pick i) 0) (Slot.order (Flags.pick i) 1) = i) _
  have ej : (base j).1 = u.1 := congrArg Prod.fst hk
  exact ⟨Q,r,idx k,n,t,j,perm,labels,reads,ej,eq,(all j perm).1,
    (all j perm).2.trans (congrArg (dihedral P (cosh ∘ L)) (Prod.ext ej eq))⟩

end CFMPA.Quant.Physical.Tower
#print axioms CFMPA.Quant.Physical.Tower.marked_slot
