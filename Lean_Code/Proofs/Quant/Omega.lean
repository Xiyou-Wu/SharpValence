import Lean_Code.Proofs.Quant.Detour
import Lean_Code.Proofs.Quant.Dihedral

/-! R2 §4 and Theorem 6.1 for arbitrarily expanded edge paths in the actual
marked development. All four labels and all intermediate labels are lifts
in the component, with no distinctness assumption on their projections. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics.Growing
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Assembly
open CFMPA.Descent CFMPA.Descent.Actual
open scoped unitInterval Classical
variable {W J T : Type} {n : W → V4} {t : J → Tile n} {P : Pairing T}

def BoundAt (t : J → Tile n) (j : J) (perm : Equiv.Perm Idx) (width : ℝ) : Prop :=
  let a := (t j).label (perm 0)
  let b := (t j).label (perm 1)
  let c := (t j).label (perm 2)
  let d := (t j).label (perm 3)
  Tiled t a b ∧ Nonempty (Poles n a b) ∧
  ∀ (p : Poles n a b) (s : W → ℝ), (∀ i, 0 < s i) →
    (∃ γ, Drawn t a b (center p s) c d γ) ∧
    ∀ γ, Drawn t a b (center p s) c d γ →
      (∀ u, γ u ≠ 0) ∧ Sharp.cornerTurn (t j) perm (variation γ) ∧
      variation γ = (center p s d / center p s c).arg ∧
      |variation γ| = width ∧ |variation γ| < 21331/6800 ∧
      variation γ = if 0 < Sharp.tileDet (t j) perm then -width else width

theorem bound_at (hn : WallNormals n) (ha : ∀ j, Ordinary (t j).A)
    (sep : SeparateTiles t) (ac : Across t ha)
    (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))
    (j : J) (perm : Equiv.Perm Idx)
    (hc : Frame.Edge.width (t j).A perm < 21331/6800) :
    BoundAt t j perm (Frame.Edge.width (t j).A perm) := by
  let a := (t j).label (perm 0)
  let b := (t j).label (perm 1)
  have ne : a ≠ b := (t j).inj.ne (perm.injective.ne (by decide))
  have g : Tiled t a b := ⟨hn,ha,sep,ac,lf,ne,j,⟨_,rfl⟩,⟨_,rfl⟩⟩
  have gt : 1 < -lorentz (n a) (n b) := by
    unfold a b
    rw [Tile.product]
    exact edge_gt_one _ (perm.injective.ne (by decide))
  refine ⟨g,poles_exist hn ne gt,fun p s hs =>
    ⟨drawn_exists g p hs (initial_face t j perm),fun γ h => ?_⟩⟩
  obtain ⟨hne,eq,_⟩ := realized g p hs h
  obtain ⟨ew,sign⟩ := corner hs j perm g p h
  rw [ew] at sign
  exact ⟨hne,branch g p hs h,eq,ew,ew.trans_lt hc,sign⟩

variable [Fintype T] [Nonempty T]

theorem actual_omega (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) :
    ∃ (Q : Flags.Pairing (T × ℤˣ)) (r : Relabel (Cover.Q P) (Glue.pairing Q)),
    ∀ b, Nonempty (Members Q b) →
      ∃ (n : ↥(Labels r b) → V4) (t : Members Q b → Tile n),
        (∀ cell, (t cell).label = label r cell) ∧
        (∀ cell i, Frame.slots (t cell).A i = cosh (L (read P ((base cell).1,i)))) ∧
        ∀ j perm, BoundAt t j perm
          (dihedral P (cosh ∘ L) ((base j).1,Glue.index (perm 0) (perm 1))) := by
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
  refine ⟨n,t,labels,readout,fun j perm => ?_⟩
  have H := Sharp.slot_read g.2.1.pos (base j).1 (readout j) perm
  rw [← H]
  exact bound_at hn ha sep ac lf _ _ (H.trans_lt (dihedral_lt P h seven g _))

end CFMPA.Quant.Axis
