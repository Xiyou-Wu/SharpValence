import Lean_Code.Proofs.Cover.Rotation
import Lean_Code.Interfaces.TowerStart
import Lean_Code.Proofs.Sharp.Tile

/-! R2 §8. Every sector in the belt contributes the angle at its
actual slot, and unbranchedness makes the slot enumeration bijective. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis CFMPA.Descent.Actual CFMP7.Winding Real
open scoped Classical ComplexConjugate
attribute [local instance] Stage.finite Stage.live

theorem single_turn {V : Type} {n : V → V4} {x y : V} (p : Poles n x y) (hn : WallNormals n)
    (u : Tile n) (σ : Equiv.Perm Idx) (hx : u.label (σ 0) = x) (hy : u.label (σ 1) = y) :
    p.turn (u.label (σ 2)) (u.label (σ 3)) = Frame.Edge.width u.A σ := by
  subst x y
  let c := u.label (σ 2)
  let d := u.label (σ 3)
  have hc := (p.znorm hn (i := c)
    ⟨u.inj.ne (σ.injective.ne (by decide)),u.inj.ne (σ.injective.ne (by decide))⟩).2.2
  have hd := (p.znorm hn (i := d)
    ⟨u.inj.ne (σ.injective.ne (by decide)),u.inj.ne (σ.injective.ne (by decide))⟩).2.2
  have h1 : rayOf (p.vec c) ≠ 0 := by intro e; exact hc (by simp [Poles.z,Axis.center,Poles.ray,e])
  have h2 : rayOf (p.vec d) ≠ 0 := by intro e; exact hd (by simp [Poles.z,Axis.center,Poles.ray,e])
  have h : (p.z d / p.z c).arg = Ball.turn (p.vec c) (p.vec d) := by
    have H := Ball.turn_coe h1 h2
    have e := Complex.arg_div_coe_angle hd hc
    have arg (u) : (p.z u).arg = (rayOf (p.vec u)).arg :=
      Complex.arg_real_mul _ (p.radius_pos hn u)
    rw [arg d,arg c] at e
    rw [turn_arg h1 h2] at H ⊢
    rw [← Complex.arg_coe_angle_toReal_eq_arg,← Complex.arg_coe_angle_toReal_eq_arg
      (conj (rayOf (p.vec c)) * rayOf (p.vec d)),e,H]
  have sep : 1 < -lorentz (p.vec (u.label (σ 0))) (p.vec (u.label (σ 1))) := by
    unfold Poles.vec
    rw [p.iso,u.product]
    exact edge_gt_one _ (σ.injective.ne (by decide))
  have e := p.aligned.turn_abs sep ((p.iso _ _).trans (hn.1 c)) ((p.iso _ _).trans (hn.1 d))
  unfold c d at e
  simp only [p.iso,u.product] at e
  exact (congrArg abs h).trans e

variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
    (seven : Seven P) (r : Relabel P (Glue.pairing Q)) {src : Stage Q}
    {x y : src.V} {d : ℕ}

theorem distinct_cells (b : Belt src.ball x y d) (u : Fin d → src.Cell)
    (supp : ∀ i, Set.range (u i).val = {x,y,b.p i.val,b.p (nxt d i.val)}) :
    Function.Injective u := by
  intro i j h
  have aux (i j : Fin d) (e : u i = u j) : i.val = j.val ∨ i.val = nxt d j.val := by
    have m : b.p i.val ∈ Set.range (u i).val := by rw [supp];simp
    rw [e,supp] at m
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    exact ((m.resolve_left (b.off false _).symm).resolve_left (b.off true _).symm).imp
      (b.inj _ _ i.isLt j.isLt) (b.inj _ _ i.isLt (Belt.next_bound j))
  apply Fin.ext
  have h1 := aux i j h
  have h2 := aux j i h.symm
  have hd := b.large
  unfold nxt at h1 h2
  split_ifs at * <;> omega

theorem target_eq (e : Flags.Edge (restricted Q)) :
    target Q e = degree P ((Component.mark Q).down r e) := by
  let a := (Component.mark Q).down r e
  have H : (Component.mark Q).projEdge e = Oriented.equiv Q (r.equiv a) :=
    ((Marking.baseEquiv r).apply_symm_apply _).symm
  rw [target,H,← Oriented.degree_eq,r.degree_eq]

include seven in
theorem slots_inj (u : Fin d → src.Cell) (inj : Function.Injective u) (k : Fin d → Fin 6)
    (e : Flags.Edge (restricted Q))
    (eq : ∀ i, (Component.mark Q).slot r (src.tag (u i)) (k i) = e) :
    Function.Injective (fun i => ((Component.mark Q).label (src.tag (u i)),k i)) := by
  intro i j h
  let f (i : Fin d) := Flags.mark (src.tag (u i),(r.slot ((Component.mark Q).label
    (src.tag (u i)),k i)).2)
  have he : Flags.edge (restricted Q) (f i) = Flags.edge (restricted Q) (f j) :=
    (eq i).trans (eq j).symm
  have hl : (Component.mark Q).flag (f i) = (Component.mark Q).flag (f j) :=
    congrArg (fun s => Flags.mark (r.slot s)) h
  have H := (Component.mark Q).lift_unique (unbranched Q) he hl
  exact inj (src.tag_injective (high seven r) (congrArg (fun z => z.1.1) H))

include seven in
theorem slot_sum (u : Fin d → src.Cell) (inj : Function.Injective u) (k : Fin d → Fin 6)
    (e : Flags.Edge (restricted Q)) (hd : d = target Q e)
    (eq : ∀ i, (Component.mark Q).slot r (src.tag (u i)) (k i) = e)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) :
    ∑ i, dihedral P (cosh ∘ L) ((Component.mark Q).label (src.tag (u i)), k i) = 2*π := by
  let a := (Component.mark Q).down r e
  let f (i : Fin d) : ↥(slots P a) := ⟨((Component.mark Q).label (src.tag (u i)),k i),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Component.mark Q).reads r _ _).symm.trans
      (congrArg _ (eq i))⟩⟩
  have hv : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j h => slots_inj seven r u inj k e eq (congrArg Subtype.val h),?_⟩
    rw [Fintype.card_fin,Fintype.card_coe,hd,target_eq r]
    rfl
  let p := Equiv.ofBijective f hv
  calc
    _ = ∑ s ∈ slots P a, dihedral P (cosh ∘ L) s := by
      conv_rhs => rw [← Finset.sum_attach]
      exact Equiv.sum_comp p (fun s => dihedral P (cosh ∘ L) s.val)
    _ = _ := g.2.1.turns a

end CFMPA.Quant.Physical.Tower
