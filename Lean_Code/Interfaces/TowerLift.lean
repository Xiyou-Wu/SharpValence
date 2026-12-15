import Lean_Code.Interfaces.Displace
import Lean_Code.Proofs.Cover.CenterFlow
import Lean_Code.Foundations.Combinatorics.RecenterTransfer

/-! R2 Lemma displace. The vertices of each actual expansion tower
embed coherently in the labels of its own developed component. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
    (w : Tower Q) (seven : Seven P) (r : Relabel P (Glue.pairing Q))

include seven r in
theorem common (src : Stage Q) (x y : src.Cell) : idx (src.tag x) = idx (src.tag y) := by
  obtain ⟨_,seq,sub⟩ := src.anchored_extension (high seven r)
  obtain ⟨a,ha⟩ := sub ⟨x,rfl⟩
  obtain ⟨b,hb⟩ := sub ⟨y,rfl⟩
  have ea : (seq.stage 0).tag a = src.tag x := congrArg Prod.fst ha
  have eb : (seq.stage 0).tag b = src.tag y := congrArg Prod.fst hb
  rw [← ea,← eb]
  exact ((seq.connected 0 a b).map seq.down).same

def origin : (w.stage 0).Cell :=
  ⟨_,((w.stage 0).used (Classical.arbitrary _)).choose_spec.1⟩

def componentRoot := idx ((w.stage 0).tag w.origin)

include seven r in
theorem sameRoot (l : ℕ) (u : (w.stage l).Cell) :
    idx ((w.stage l).tag u) = w.componentRoot := by
  induction l with
  | zero => exact common seven r _ _ _
  | succ l ih =>
    obtain ⟨v,hv,_⟩ := (w.stage l).used (Classical.arbitrary _)
    rw [common seven r _ u ((w.step l).lift ⟨v,hv⟩),(w.step l).tag_lift]
    exact ih _

def chamber (l : ℕ) (u : (w.stage l).Cell) : Members Q w.componentRoot :=
  ⟨_,w.sameRoot seven r l u⟩

include seven in
theorem in_labels (l : ℕ) (v : (w.stage l).V) :
    (w.stage l).liftVertex v ∈ Labels r w.componentRoot := by
  obtain ⟨u,i,rfl⟩ := (w.stage l).corner_exists v
  let c := w.chamber seven r l u
  let σ := r.σ ((Component.mark Q).label c.val)
  refine ⟨(c,σ.symm i),?_⟩
  rw [Stage.liftVertex_verts]
  change vertexOf _ _ (σ (σ.symm i)) = _
  rw [Equiv.apply_symm_apply]
  rfl

def address : w.Address ↥(Labels r w.componentRoot) where
  code l := ⟨fun v => ⟨_,w.in_labels seven r l v⟩,
    fun _ _ e => (w.stage l).liftVertex_injective (high seven r) (congrArg Subtype.val e)⟩
  keep l v := Subtype.ext ((w.step l).toLink.liftVertex_inc v)

theorem read_label (l : ℕ) (u : (w.stage l).Cell) (v : (w.stage l).V)
    (hv : v ∈ Set.range u.val) :
    ∃ i, label r (w.chamber seven r l u) i = (w.address seven r).code l v := by
  rw [← Stage.verts_range] at hv
  obtain ⟨i,rfl⟩ := hv
  let c := w.chamber seven r l u
  let σ := r.σ ((Component.mark Q).label c.val)
  refine ⟨σ.symm i,Subtype.ext ?_⟩
  change vertexOf _ _ (σ (σ.symm i)) = (w.stage l).liftVertex _
  rw [Equiv.apply_symm_apply,Stage.liftVertex_verts]
  rfl

variable {n : ↥(Labels r w.componentRoot) → V4}
  {t : Members Q w.componentRoot → Tile n} (labels : ∀ u, (t u).label = label r u)
include labels

theorem rim_lift (l : ℕ) {i j : (w.stage l).V} (h : rim (w.stage l).ball i j) :
    OnEdge t ((w.address seven r).code l i) ((w.address seven r).code l j) := by
  obtain ⟨z,⟨_,_,_,u,hu,⟨hi,hj⟩,_⟩,_⟩ := h
  obtain ⟨v,hv⟩ := w.read_label seven r l ⟨u,hu⟩ i hi
  obtain ⟨s,hs⟩ := w.read_label seven r l ⟨u,hu⟩ j hj
  refine ⟨w.chamber seven r l ⟨u,hu⟩,v,s,?_,?_⟩
  · rw [labels]; exact hv
  rw [labels]; exact hs

omit labels in
theorem Address.fresh {V : Type} (A : w.Address V) (l : ℕ) {z : V}
    (hz : z ∈ A.flow.G l) (u : (w.stage 0).V) : z ≠ A.code 0 u := by
  intro he
  apply (Finset.mem_sdiff.mp hz).2
  rw [he]
  exact A.mono (Nat.zero_le l) (A.mem.mpr ⟨u,rfl⟩)

theorem onLift (a b : (w.stage 0).V) :
    let A := w.address seven r
    OnLift t (A.code 0 a) (A.code 0 b) A.flow := by
  intro A
  constructor
  · intro l z hz
    exact ⟨A.fresh w l hz a,A.fresh w l hz b⟩
  intro l x
  obtain ⟨i,j,h,hi,hj⟩ := A.rim l x
  rw [hi,hj]
  exact w.rim_lift seven r labels l h

end CFMPA.Quant.Physical.Tower
