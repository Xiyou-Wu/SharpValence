import Lean_Code.Interfaces.CycleAdapter
import Lean_Code.Interfaces.DisplaceActual
import Lean_Code.Proofs.Quant.CycleBounds

/-! R2 §8. The two full cyclic flows, their initial slot, and every
positive generation are read on one actual wall region. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis CFMPA.LengthBudget CFMPA.Cover.Layers CFMPA.Descent.Actual
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] [Nonempty T]

theorem cyclic_setup (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (u : SlotAt T) :
    ∃ (B : Flags.Pairing (T × ℤˣ)) (r : Relabel (Cover.Q P) (Glue.pairing B))
      (w : Tower B) (D : Size) (fr : Frame w D)
      (n : ↥(Labels r w.componentRoot) → V4) (t : Members B w.componentRoot → Tile n)
      (a : fr.Placement ↥(Labels r w.componentRoot)) (p : Poles n (a.pole true) (a.pole false)),
      D.val = degree P (read P u) ∧ p.H = L (read P u) ∧ WallNormals n ∧
      (∀ j, (t j).label = label r j) ∧
      (∀ j i, CFMP7.Frame.slots (t j).A i = Real.cosh (L (read P ((base j).1,i)))) ∧
      OnLift t (a.pole true) (a.pole false) a.flow := by
  obtain ⟨B,r,dev⟩ := Tower.actual_marked P h seven g
  obtain ⟨k,hk⟩ := Component.onto B (u.1,1)
  have he : ∀ i, (Slot.endpoints i).1 ≠ (Slot.endpoints i).2 ∧
      Glue.index (Slot.endpoints i).1 (Slot.endpoints i).2 = i := by decide
  let i := (Slot.endpoints u.2).1
  let j := (Slot.endpoints u.2).2
  have ne : i ≠ j := (he _).1
  have eq : Glue.index i j = u.2 := (he _).2
  obtain ⟨w,c,D,⟨fr⟩,hD,tag,hx,hy⟩ := cyclic_seed seven r
    (Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp h)) k i j ne
  rw [hk,eq] at hD
  let sev := Cover.seven P seven
  let z := w.chamber sev r 0 c
  let A := w.address sev r
  let a := fr.place A
  obtain ⟨n,t,labels,reads,marked⟩ := dev w.componentRoot ⟨z⟩
  obtain ⟨_,_,_,_,_,_,_,_,H,_⟩ := (marked z (Equiv.refl _)).1
  have hn := H.hn
  have hl (l : Idx) : (t z).label l = a.code 0 (vert r c l) := by
    rw [labels]
    apply Subtype.ext
    change vertexOf _ _ (r.σ (tet c) l) =
      (w.stage 0).liftVertex ((w.stage 0).verts c (r.σ (tet c) l))
    rw [Stage.liftVertex_verts]; rfl
  have h1 : (t z).label i = a.pole true := by rw [Frame.Placement.pole,hx,hl]
  have h2 : (t z).label j = a.pole false := by rw [Frame.Placement.pole,hy,hl]
  have ez : (base z).1 = u.1 := congrArg Prod.fst ((congrArg (Component.mark B).label tag).trans hk)
  have e : -lorentz (n (a.pole true)) (n (a.pole false)) = Real.cosh (L (read P u)) := by
    rw [← h1,← h2,Tile.product]
    change edge (t z).A i j = _
    rw [read_pair _ _ _ ne,reads,ez,eq]
  obtain ⟨p⟩ := poles_exist hn a.double.ne (e.trans_gt (g.2.1.pos (read P u)))
  refine ⟨B,r,w,D,fr,n,t,a,p,hD,?_,hn,labels,reads,?_,?_⟩
  · exact Real.cosh_strictMonoOn.injOn p.height.1.le (g.1 _).le (p.height.2.2.trans e)
  · intro l v hv
    exact ⟨a.fresh l hv _,a.fresh l hv _⟩
  intro l x
  obtain ⟨i,j,h,hi,hj⟩ := a.rim l x
  rw [hi,hj]
  exact w.rim_lift sev r labels l h

end CFMPA.Quant.Physical.Cycle
#print axioms CFMPA.Quant.Physical.Cycle.cyclic_setup
