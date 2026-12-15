import Lean_Code.Proofs.Descent.Development
import Lean_Code.Proofs.Bridge
import Lean_Code.Foundations.Assembly.BackcheckTower

/-! R2, 1820–1851, alternative route through the actual CFMP7 development.
Undo the relabelling on the lifted component. Use its specified partners,
including when the base has self-gluings. -/
noncomputable section
namespace CFMPA.Descent.Actual
open CFMP7 CFMP7.Assembly CFMP7.Combinatorics CFMP7.Combinatorics.Component
  CFMP7.Combinatorics.Growing CFMP7.Descent.Rigidity CFMP7.Spec
open CFMP7.Realization (Idx)
open scoped Classical Topology

variable {T : Type} {P : Realization.Pairing T} {Q : Flags.Pairing T}
  (r : Relabel P (Glue.pairing Q)) {b : T}

def base (j : Members Q b) : T := (Component.mark Q).label j.val

def next (j : Members Q b) (i : Idx) : Members Q b :=
  ⟨((restricted Q).mate (j.val,r.σ (base j) i)).1,(idx_cross _).trans j.property⟩

theorem next_base (j : Members Q b) (i : Idx) :
    base (next r j i) = P.mate (base j) i := (r.same (base j) i).1

theorem transport (j : Members Q b) (i l : Idx) :
    r.σ (base (next r j i)) (P.label (base j) i l) =
      Glue.transport (restricted Q) (j.val,r.σ (base j) i) (r.σ (base j) l) := by
  rw [next_base]
  exact ((r.same (base j) i).2 l).symm

def lifted (b : T) : Realization.Pairing (Members Q b) where
  mate := next r
  label j i := P.label (base j) i
  reverse j i := by
    apply Subtype.ext
    let f := (j.val,r.σ (base j) i)
    change ((restricted Q).mate ((next r j i).val,
      r.σ (base (next r j i)) (P.label (base j) i i))).1 = _
    rw [transport]
    change ((restricted Q).mate (((restricted Q).mate f).1,
      Glue.transport (restricted Q) f f.2)).1 = _
    rw [Glue.transport_missed,Prod.mk.eta,(restricted Q).twice]
  invLabel j i := by rw [next_base,P.invLabel]
  free j i := (P.free (base j) i).imp (fun h e => h ((next_base r j i).symm.trans
    (congrArg base e))) id

theorem shares {n : ↥(Labels r b) → V4} {tiles : Members Q b → Tile n}
    (labels : ∀ cell, (tiles cell).label = label r cell) :
    Development.Shares (lifted r b) tiles := by
  intro j i l ne
  rw [labels,labels]
  apply Subtype.ext
  change vertexOf (restricted Q) (next r j i).val
    (r.σ (base (next r j i)) (P.label (base j) i l)) =
    vertexOf (restricted Q) j.val (r.σ (base j) l)
  rw [transport]
  exact (Quot.sound (AtFace.face (j.val,r.σ (base j) i)
    (r.σ (base j) l) ((r.σ (base j)).injective.ne ne))).symm

variable [Fintype T] [Nonempty T]

def Develops (d : Spec.Edge P → ℝ) (b : T) : Prop :=
  ∃ (n : ↥(Labels r b) → V4) (tiles : Members Q b → Tile n)
    (hn : WallNormals n) (sp : Development.Shares (lifted r b) tiles),
    (∀ cell, (tiles cell).label = label r cell) ∧
    (∀ cell i, Frame.slots (tiles cell).A i = Real.cosh (d (read P (base cell,i)))) ∧
    (∀ cell, Realization.Ordinary (tiles cell).A) ∧ SeparateTiles tiles ∧
    (∀ move first last, lorentz (n (permLabels r move b first))
      (n (permLabels r move b last)) = lorentz (n first) (n last)) ∧
    ∃ h : Realization.Glued (Development.compatible sp) ≃ₜ wallRegion n,
      (∀ j x, (h (point (Development.compatible sp) j x)).val = (tiles j).point hn x) ∧
      ∀ z, (h z).val ∈ frontier (wallRegion n) ↔ z ∈ boundary (Development.compatible sp)

def DevelopsFinite (d : Spec.Edge P → ℝ) (b : T) : Prop :=
  ∃ (n : ↥(Labels r b) → V4) (tiles : Members Q b → Tile n)
    (hn : WallNormals n) (sp : Development.Shares (lifted r b) tiles),
    (∀ cell, (tiles cell).label = label r cell) ∧
    (∀ cell i, Frame.slots (tiles cell).A i = Real.cosh (d (read P (base cell,i)))) ∧
    (∀ cell, Realization.Ordinary (tiles cell).A) ∧ SeparateTiles tiles ∧
    (∀ move first last, lorentz (n (permLabels r move b first))
      (n (permLabels r move b last)) = lorentz (n first) (n last)) ∧
    LocallyFinite (fun j => Set.range ((tiles j).point hn)) ∧
    ∃ h : Realization.Glued (Development.compatible sp) ≃ₜ wallRegion n,
      (∀ j x, (h (point (Development.compatible sp) j x)).val = (tiles j).point hn x) ∧
      ∀ z, (h z).val ∈ frontier (wallRegion n) ↔ z ∈ boundary (Development.compatible sp)

theorem actual_finite (seven : Seven P) :
    ∃ d : Spec.Edge P → ℝ, Geometry P d ∧
      ∀ b, Nonempty (Members Q b) → DevelopsFinite r d b := by
  let tower := Assembly.Actual.tower seven r
  let up := (canonical Q r).up
  letI := (canonical Q r).count
  letI := Marking.countable_edges (canonical Q r).R
  let pts (index : ℕ) (u : T) := (Assembly.Actual.chosen seven r index u
    ⟨_,Assembly.Actual.controlled (Assembly.Actual.raw seven r index u) seven r⟩).choose
  have bound (index : ℕ) (u : T) := (Assembly.Actual.chosen seven r index u
    ⟨_,Assembly.Actual.controlled (Assembly.Actual.raw seven r index u) seven r⟩).choose_spec
  have stages := up.stages_of_chosen tower.exhaustion pts bound tower.sectors_full
  obtain ⟨l,limit,sample,mono,tends⟩ := up.limit_data seven stages
  have positive := fun index u cell mem => ((bound index u).2.1 cell mem).1
  have deck := tower.deck_development pts seven limit mono tends
    (Assembly.Actual.shell seven r) positive
  obtain ⟨d,hd,hpos,closed⟩ := deck.closed seven limit
  have orient : Orientable P := ⟨Q,r.σ,r.same⟩
  refine ⟨d,⟨fun e => (hpos e).1,closed,marked_pieces _,closed.atlas orient⟩,?_⟩
  obtain ⟨_,_,_,dev⟩ := tower.common_development pts limit mono tends
    (Assembly.Actual.shell seven r) positive
  intro b live
  let root := Classical.choice live
  obtain ⟨n,tiles,_,hn,sep,labels,reads⟩ := dev b root
  obtain ⟨radius,greater,_,bounded⟩ := Lifts.compact_lift_shapes seven limit
  have shapes (j : Members Q b) : Frame.slots (tiles j).A ∈ Frame.shapeSet radius := by
    rw [reads]; exact (bounded _).1
  have ordinary (j : Members Q b) := ordinary_of_shape (shapes j)
  have finite := tile_locallyFinite hn tiles sep.distinct (sub_pos.mpr greater)
    (fun j => bounded_of_shape (shapes j))
  have sp := shares r labels
  have fixed := (Backcheck.branch tower seven limit root hn sep labels reads).1
  refine ⟨n,tiles,hn,sp,labels,?_,ordinary,sep,fixed,finite,Development.global hn sp ordinary sep finite⟩
  intro cell i
  rw [reads]
  change Real.cosh (l (up.slot cell.val i)) = Real.cosh (d (read P (up.block cell.val,i)))
  rw [← up.reads]
  exact congrArg Real.cosh (hd _).symm

theorem actual (seven : Seven P) :
    ∃ d : Spec.Edge P → ℝ, Geometry P d ∧
      ∀ b, Nonempty (Members Q b) → Develops r d b := by
  obtain ⟨d,g,dev⟩ := actual_finite r seven
  refine ⟨d,g,fun b hb => ?_⟩
  obtain ⟨n,t,hn,sp,labels,reads,ha,sep,move,_,homeo⟩ := dev b hb
  exact ⟨n,t,hn,sp,labels,reads,ha,sep,move,homeo⟩

end CFMPA.Descent.Actual
