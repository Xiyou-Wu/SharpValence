import Lean_Code.Interfaces.TowerLift

/-! R2 Lemma displace. Identify the initial chamber of a physical
tower by its two pole vertices and the oriented angular edge. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis
open scoped Classical
attribute [local instance] Stage.finite Stage.live

namespace Begin
variable {V : Type} {D : Ball.Complex V} (f : Begin D)
def order : Fin 4 → V := ![f.ang.side false,f.ang.side true,f.ang.c,f.ang.d]

theorem order_inj : Function.Injective f.order := by
  obtain ⟨cd,ca,da,_⟩ := (f.ang.faces false).1
  obtain ⟨_,cb,db,_⟩ := (f.ang.faces true).1
  have ab := f.ang.inj.ne (by decide : false ≠ true)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [order,ca,cb,da,db,cd,ab,ca.symm,cb.symm,
    da.symm,db.symm,cd.symm,ab.symm]

theorem order_block : ∃ t ∈ D.blocks, ∀ i, f.order i ∈ Set.range t := by
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp f.ang_price
  obtain ⟨_,_,_,t,ht,⟨hc,hd⟩,ha⟩ := (f.ang.faces false).1
  obtain ⟨_,_,_,v,hv,he,hb⟩ := (f.ang.faces true).1
  have tu := Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨ht,⟨hc,hd⟩⟩ :
    t ∈ ({u} : Finset _))
  have vu := Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨hv,he⟩ :
    v ∈ ({u} : Finset _))
  have eq := vu.trans tu.symm
  rw [eq] at hb
  refine ⟨t,ht,fun i => ?_⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  exact hd
end Begin

namespace Tower
variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
    (w : Tower Q) (seven : Seven P) (r : Relabel P (Glue.pairing Q))

theorem placement : ∃ j : Members Q w.componentRoot, ∃ σ : Equiv.Perm Idx, ∀ i,
    label r j (σ i) = (w.address seven r).code 0 (w.start.order i) := by
  obtain ⟨u,hu,h⟩ := w.start.order_block
  choose v hv using fun i => w.read_label seven r 0 ⟨u,hu⟩ _ (h i)
  have he : Function.Injective v := by
    intro i j e
    apply w.start.order_inj
    apply ((w.address seven r).code 0).injective
    rw [← hv,← hv,e]
  exact ⟨_,Equiv.ofBijective v (Finite.injective_iff_bijective.mp he),hv⟩

namespace Address
variable {V : Type} (A : w.Address V)

theorem angle_src (x : X 0) (hx : 0 < weight none 0 x) :
    A.flow.src 0 x = A.code 0 w.start.ang.c ∧ A.flow.dst 0 x = A.code 0 w.start.ang.d := by
  change Root at x
  rcases x with _|⟨b,i⟩
  · exact ⟨rfl,rfl⟩
  change 0 < if root.flow (some (b,i)) = none then initial (some (b,i)) else 0 at hx
  simp [root] at hx

theorem angle_unit : ∑ x, weight none 0 x = 1 := by
  change ∑ x : Root, (if root.flow x = none then initial x else 0) = 1
  rw [Fintype.sum_option]
  simp [root,initial]
end Address
end Tower
end CFMPA.Quant.Physical
