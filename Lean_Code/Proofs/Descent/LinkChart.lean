import Lean_Code.Proofs.Descent.Incidence

/-! Compact triangles on the actual marked boundary. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.Spec
  CFMPA.Descent.Germ CFMPA.Cover.Charts Set Filter Topology
open scoped Classical

def cutSet (i : Idx) := {x : Vec | Block standard x ∧ x i = 2/3}
abbrev Cut (i : Idx) := ↥(cutSet i)
def sideSet (i l : Idx) := {x : Vec | x ∈ cutSet i ∧ x l = 0}
abbrev Side (i l : Idx) := ↥(sideSet i l)

variable {T : Type} (P : Pairing T)
abbrev Rim := ↥(boundary (standard_compatible P))
abbrev K (a : Triangle T) := Cut a.2

theorem cut_compact (i : Idx) : IsCompact (cutSet i) :=
  (compact_block standard).inter_right (isClosed_eq (continuous_apply i) continuous_const)

instance compact_cut (i : Idx) : CompactSpace (Cut i) :=
  isCompact_iff_compactSpace.mp (cut_compact i)

theorem cut_convex (i : Idx) : Convex ℝ (cutSet i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨PathMetric.block_convex standard hx.1 hy.1 ha hb hab,?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx.2,hy.2,← add_mul,hab,one_mul]

instance connected_cut (i : Idx) : PreconnectedSpace (Cut i) :=
  Subtype.preconnectedSpace (cut_convex i).isPreconnected

theorem side_convex (i l : Idx) : Convex ℝ (sideSet i l) := by
  intro x hx y hy a b ha hb hab
  refine ⟨cut_convex i hx.1 hy.1 ha hb hab,?_⟩
  simp [hx.2,hy.2]

instance connected_side (i l : Idx) : PreconnectedSpace (Side i l) :=
  Subtype.preconnectedSpace (side_convex i l).isPreconnected

theorem cut_iff {x : Vec} (h : Block standard x) (i : Idx) :
    row standard x i = 0 ↔ x i = 2/3 := by
  rw [standard_row,show mass x = 1 from h.total]
  constructor <;> intro H <;> linarith

def model {i : Idx} (x : Cut i) : Model := ⟨x.val,x.property.1⟩

def q (a : Triangle T) (x : K a) : Rim P :=
  ⟨base P a.1 (model x),a.1,model x,a.2,(cut_iff x.property.1 a.2).mpr x.property.2,rfl⟩

theorem continuous_q (a : Triangle T) : Continuous (q P a) := by
  have hc : Continuous (fun x : K a => model x) := continuous_subtype_val.subtype_mk _
  have hb : Continuous (base P a.1) := continuous_quot_mk.comp continuous_sigmaMk
  exact (hb.comp hc).subtype_mk _

theorem q_onto (x : Rim P) : ∃ a y, q P a y = x := by
  obtain ⟨x,t,y,i,h,rfl⟩ := x
  exact ⟨(t,i),⟨y.val,y.property,(cut_iff y.property i).mp h⟩,rfl⟩

theorem compact_rim [Finite T] : CompactSpace (Rim P) := by
  constructor
  have e : (univ : Set (Rim P)) = ⋃ a, range (q P a) := by
    ext x
    exact ⟨fun _ => mem_iUnion.mpr (q_onto P x),fun _ => trivial⟩
  rw [e]
  exact isCompact_iUnion fun a => isCompact_range (continuous_q P a)

theorem t2_rim [Finite T] : T2Space (Rim P) := by
  haveI := glued_t2 (standard_compatible P)
  infer_instance

variable {i j l : Idx}

def polePoint (ij : j ≠ i) : Cut i :=
  ⟨corner standard i j,(corner_mem standard ij.symm).1,
    (cut_iff (corner_mem standard ij.symm).1 i).mp (corner_mem standard ij.symm).2⟩

theorem pole_zero (ij : j ≠ i) (li : l ≠ i) (lj : l ≠ j) :
    (polePoint ij).val l = 0 := by simp [polePoint,corner,scale,ray,li,lj]

theorem pole_nonzero (ij : j ≠ i) : (polePoint ij).val j ≠ 0 := by
  norm_num [polePoint,corner,scale,ray,edge,standard,ij,ij.symm]

theorem pole_other (ij : j ≠ i) {k : Idx} (ki : k ≠ i) (h : (polePoint ij).val k ≠ 0) :
    k = j := by_contra fun e => h (pole_zero ij ki e)

def movedCut (σ : Equiv.Perm Idx) (x : Cut i) : Cut (σ i) :=
  ⟨move σ x.val,(moved σ (model x)).property,(move_at _ _ _).trans x.property.2⟩

theorem moved_pole (σ : Equiv.Perm Idx) (ij : j ≠ i) :
    movedCut σ (polePoint ij) = polePoint (σ.injective.ne ij) := by
  apply Subtype.ext
  funext k
  obtain ⟨w,rfl⟩ := σ.surjective k
  simp [movedCut,move,polePoint,corner,scale,ray,edge,standard]

theorem seam_q (t : T) (x : Cut i) (l : Idx) (h : x.val l = 0) :
    q P (t,i) x = q P (P.mate t l,P.label t l i) (movedCut (P.label t l) x) :=
  Subtype.ext (base_move P t (model x) l h)

def includeSide (x : Side i l) : Cut i := ⟨x.val,x.property.1⟩

theorem side_cont : Continuous (@includeSide i l) := continuous_subtype_val.subtype_mk _

theorem moved_side_cont (σ : Equiv.Perm Idx) :
    Continuous (fun x : Side i l => movedCut σ (includeSide x)) := by
  have he : Continuous (fun x : Side i l => move σ x.val) :=
    continuous_pi fun j => (continuous_apply (σ.symm j)).comp continuous_subtype_val
  exact he.subtype_mk _

abbrev Lift (T : Type) := ∀ a : Triangle T, K a → F

def colors (f : Lift T) (s : Occ T) : F := f s.1 (polePoint s.2.property)

def Matches (f : Lift T) : Prop :=
  ∀ (t : T) (i l : Idx) (x y : Cut i), x.val l = 0 → y.val l = 0 →
    f (t,i) x - f (P.mate t l,P.label t l i) (movedCut (P.label t l) x) =
    f (t,i) y - f (P.mate t l,P.label t l i) (movedCut (P.label t l) y)

theorem matches_valid {f : Lift T} (hf : Matches P f) : Valid P (colors f) := by
  intro t i l li j k ji ki jl kl
  have h := hf t i l (polePoint ji) (polePoint ki)
    (pole_zero ji li jl.symm) (pole_zero ki li kl.symm)
  rw [moved_pole,moved_pole] at h
  exact h

theorem potentials_match (a : Cocycle (Rim P)) (h : Lift T)
    (hh : ∀ t, Potential a (q P t) (h t)) : Matches P h := by
  intro t i l x y hx hy
  let s := (P.mate t l,P.label t l i)
  let σ := P.label t l
  have hl := (hh (t,i)).pull (side_cont (i := i) (l := l))
  have hr := (hh s).pull (moved_side_cont (i := i) (l := l) σ)
  have he : q P (t,i) ∘ (@includeSide i l) = q P s ∘ fun z => movedCut σ (includeSide z) :=
    funext fun z => seam_q P t _ _ z.property.2
  rw [← he] at hr
  exact hl.unique hr ⟨x.val,x.property,hx⟩ ⟨y.val,y.property,hy⟩

theorem solve (a : Cocycle (Rim P)) : ∃ h : Lift T, ∀ t, Potential a (q P t) (h t) := by
  choose h hh using fun t : Triangle T =>
    convex_potential (cut_compact t.2) (cut_convex t.2) a (q P t) (continuous_q P t)
  exact ⟨h,hh⟩

end CFMPA.Descent.Link
