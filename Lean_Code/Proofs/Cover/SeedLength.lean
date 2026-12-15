import Lean_Code.Proofs.Cover.BranchLength
import Lean_Code.Proofs.Cover.Growth
import Lean_Code.Interfaces.DisplaceActual

/-! R2 §8, passage from the actual lifted star of any edge of any
admissible pairing to the degree and length of that edge. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis Real
open CFMPA.Descent CFMPA.Descent.Actual CFMPA.Cover CFMPA.Cover.Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] [Nonempty T]


theorem on_seed (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (test : ℝ → Prop)
    (hyp : ∀ {U : Type} [Fintype U] [Nonempty U] {P : Pairing U} {Q : Flags.Pairing U}
      (w : Tower Q) (seven : Seven P) (rel : Relabel P (Glue.pairing Q))
      {n : ↥(Labels rel w.componentRoot) → V4} {t : Members Q w.componentRoot → Tile n},
      (∀ u, (t u).label = label rel u) → WallNormals n →
      ∀ {L : Spec.Edge P → ℝ}, Geometry P L →
      (∀ j i, Frame.slots (t j).A i = Real.cosh (L (read P (base j,i)))) →
      ∀ {x y : (w.stage 0).V}, SeedStar.Single (w.stage 0).ball x y →
      ∀ {d : ℕ} (_r : Belt (w.stage 0).ball x y d), d = valence (w.stage 0).ball x y →
      ∀ (p : Poles n ((w.address seven rel).code 0 y) ((w.address seven rel).code 0 x)),
      test (d*p.H))
    (e : Spec.Edge P) : test (degree P e * L e) := by
  obtain ⟨A,numbering,compat⟩ := Cover.orientable P
  let rel : Relabel (Cover.Q P) (Glue.pairing A) := ⟨numbering,compat⟩
  let large := Cover.seven P seven
  have hf := Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp h)
  let f := Descent.projection P hf
  obtain ⟨d,hd,dev⟩ := actual_finite rel large
  have he : (cosh ∘ L) ∘ f.edge = cosh ∘ d :=
    closed_unique _ ((f.closed_iff (X := cosh ∘ L)).mpr g.2.1) hd.2.1
  obtain ⟨⟨u,i⟩,rfl⟩ := Quot.exists_rep e
  let σ : Equiv.Perm Idx := Equiv.ofBijective _ (Slot.order_bijective (Flags.pick i))
  have ij : Glue.index (σ 0) (σ 1) = i :=
    (by decide : ∀ j, Glue.index (Slot.order (Flags.pick j) 0) (Slot.order (Flags.pick j) 1) = j) _
  have ne := σ.injective.ne (by decide : (0 : Idx) ≠ 1)
  obtain ⟨s,c,lab,star,count⟩ := Layers.grow_at rel hf seven u (σ 0) (σ 1) ne
  obtain ⟨r,_,_⟩ := cyclic_belt (s.stage 0).ok star.axis c.val c.property (star.cover _ c.property)
  obtain ⟨start,_⟩ := r.build (s.stage 0).ok (s.stage 0).long star
  let step (m) : Stage.Rise (s.stage m) (s.stage (m+1)) :=
    let z := s.next m
    ⟨z.toLink,z.layer,z.full,z.done,z.left,z.right⟩
  let w : Tower A := ⟨s.stage,step,start⟩
  let a := w.address large rel
  let j := w.chamber large rel 0 c
  obtain ⟨n,t,hn,_,labels,reads,_⟩ := dev w.componentRoot ⟨j⟩
  have eq (k : Idx) : (t j).label k = a.code 0 (vert rel c k) := by
    rw [labels]
    apply Subtype.ext
    change vertexOf _ _ (rel.σ (tet c) k) = (s.stage 0).liftVertex (vert rel c k)
    rw [vert,Stage.liftVertex_verts]
    rfl
  have pr : -lorentz (n (a.code 0 (vert rel c (σ 1)))) (n (a.code 0 (vert rel c (σ 0)))) =
      cosh (L (read P (u,i))) := by
    rw [←eq,←eq,Tile.product]
    change edge _ _ _ = _
    rw [edge_swap,read_pair _ _ _ ne,ij,reads]
    refine (congrFun he (read (Cover.Q P) (base j,i))).symm.trans ?_
    change cosh (L (read P ((tet c).1,i))) = _
    rw [lab]
  obtain ⟨p⟩ := poles_exist hn ((a.code 0).injective.ne star.axis.1.symm)
    (by rw [pr];exact Gram.cosh_gt_one (g.1 _))
  have hp : p.H = L (read P (u,i)) :=
    cosh_strictMonoOn.injOn p.height.1.le (g.1 _).le (p.height.2.2.trans pr)
  have bound := hyp w large rel labels hn hd reads star r rfl p
  rw [hp,←star.card,count,ij] at bound
  exact bound

end CFMPA.Quant.Physical.Tower

