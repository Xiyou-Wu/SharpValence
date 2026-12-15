import Lean_Code.Interfaces.TransferTree
import Lean_Code.Proofs.Global.Detour

/-! The observer cutoff in an arbitrary metric target is nonvacuous.
Transfer finite forbidden windows from its lifted chambers to the
actual combinatorial growing tower. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMPA.Kojima CFMPA.Descent CFMPA.Descent.Marking CFMPA.Family CFMPA.Volume
open CFMPA.Cover.Charts
variable {V U : Type} [Fintype V] {P : Pairing V} {Q : Flags.Pairing (V × ℤˣ)}
    (r : Relabel (Cover.Q P) (Glue.pairing Q)) {b : V × ℤˣ}
    {m : U → V4}

private theorem erased (o : Review.NoReturn P) (conn : FaceConnected P)
    (j : Members Q b)
    {A : V → Realization.Gram} (c : Compatible P A)
    {B : Members Q b → Realization.Gram} (d : Compatible (Actual.lifted r b) B)
    (he : ∀ j, B j = A (Actual.base j).1) :
    ∃ p : Glued d → Glued c, IsCoveringMap p ∧
      ∀ j (x : Piece (B j)) (y : Piece (A (Actual.base j).1)), x.val = y.val →
        p (point d j x) = point c (Actual.base j).1 y := by
  let S := Weak.eraseSystem P o (Lift.system r b)
  have onto : Function.Surjective S.label := by
    intro t
    induction conn (S.label j) t with
    | refl => exact ⟨j,rfl⟩
    | tail _ z ih =>
      obtain ⟨i,rfl⟩ := z
      obtain ⟨k,rfl⟩ := ih
      obtain ⟨l,h,_⟩ := S.mate k i
      exact ⟨l,h⟩
  let f := fixedCoreHomeomorph d
  let g := fixedCoreHomeomorph c
  refine ⟨g.symm ∘ S.p ∘ f, ((S.covering onto).comp_homeomorph f).homeomorph_comp g.symm,?_⟩
  intro k x y e
  apply g.injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  change S.p (S.chart k (blockHomeomorph (B k) standard x)) =
    base P (Actual.base k).1 (blockHomeomorph (A (Actual.base k).1) standard y)
  rw [S.project]
  apply congrArg (base P (Actual.base k).1)
  apply Subtype.ext
  change changeBlock (B k) standard x.val = changeBlock (A (Actual.base k).1) standard y.val
  rw [e,he]

variable [Nonempty V] {L : Edge P → ℝ} {s : Closed P (Real.cosh ∘ L)}
    {δ : MetricSpace (Glued (gramOf_compatible (edgeMap P) _ s.pos))}
    {q : wallRegion m → Glued (gramOf_compatible (edgeMap P) _ s.pos)}
    (C : Kojima.Chamber (gramOf_compatible (edgeMap P) _ s.pos) δ m q)

theorem target_tree (conn : FaceConnected P) (o : Review.NoReturn P) (sev : Seven P)
    (x : BlockLift (gramOf_compatible (edgeMap P) _ s.pos) q) (σ : Equiv.Perm Idx)
    (D : Set (BlockLift (gramOf_compatible (edgeMap P) _ s.pos) q)) (hD : D.Finite) :
    OuterTree C.tile ((C.tile x).label (σ 0)) ((C.tile x).label (σ 1)) D
      ((C.tile x).label (σ 2)) ((C.tile x).label (σ 3)) := by
  obtain ⟨Q,numbering,compat⟩ := Cover.orientable P
  let r : Relabel (Cover.Q P) (Glue.pairing Q) := ⟨numbering,compat⟩
  let f := Descent.projection P (Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp o))
  obtain ⟨d,hd,dev⟩ := Actual.actual_finite r (Cover.seven P sev)
  have he : (Real.cosh ∘ L) ∘ f.edge = Real.cosh ∘ d :=
    closed_unique _ ((f.closed_iff (X := Real.cosh ∘ L)).mpr s) hd.2.1
  obtain ⟨k,hk⟩ := Component.onto Q (x.base,1)
  let j : Members Q (idx k) := ⟨k,rfl⟩
  obtain ⟨n,t,hn,sp,hl,reads,ha,sep,_,_,φ,hφ,_⟩ := dev (idx k) ⟨j⟩
  let c := gramOf_compatible (edgeMap P) _ s.pos
  have eq (z) : (t z).A = gramOf (edgeMap P) _ s.pos (Actual.base z).1 := by
    apply slots_inj
    funext i
    exact (reads z i).trans ((congrFun he (read (Cover.Q P) (Actual.base z,i))).symm.trans
      (slots_base P s.pos _ _).symm)
  obtain ⟨p,hp,proj⟩ := erased r o conn j c (Development.compatible sp) eq
  refine pushed_tree C hn sep (hp.comp_homeomorph φ.symm) _ eq ?_ x j
    (congrArg Prod.fst hk) σ (outer_tree r (Cover.seven P sev) t hl j σ) D hD
  intro i y z hy
  have e : blockLift hn (t i) y = φ (point (Development.compatible sp) i y) :=
    Subtype.ext (hφ i y).symm
  rw [e,Function.comp_apply,φ.symm_apply_apply]
  exact proj i y z hy

end CFMPA.Quant.Axis.Poles
#print axioms CFMPA.Quant.Axis.Poles.target_tree
