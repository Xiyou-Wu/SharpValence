import Lean_Code.Interfaces.DiskMoves
import Lean_Code.Proofs.Hessian.Spokes
import Lean_Code.Proofs.Quant.Budgets

/-! R2 Proposition annulus. Produce the marked tower around any chosen
ordered edge in any component. The two complementary labels are ordered
by the actual angular flow. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis CFMPA.Radial CFMP7.Winding
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
    (seven : Seven P) (r : Relabel P (Glue.pairing Q))

include seven r in
theorem seeded (sheet : Sheet Q) (i j : Idx) (ne : i ≠ j) :
    ∃ w : Tower Q, ∃ c : (w.stage 0).Cell,
      (w.stage 0).tag c = sheet ∧ (w.stage 0).verts c = c.val ∧
      w.start.ang.side true = c.val i ∧ w.start.ang.side false = c.val j ∧
      w.start.ang.c ∈ Set.range c.val ∧ w.start.ang.d ∈ Set.range c.val := by
  obtain ⟨src,c,tag,straight,star⟩ := SeedStar.single seven r sheet ne.symm
  obtain ⟨f,ha,hb,hc,hd⟩ := seed_begin src.ok src.long star c.val c.property
  let stage : ℕ → Stage Q := Nat.rec src (fun _ x => (x.rise (high seven r)).choose)
  let step (m) : Stage.Rise (stage m) (stage (m+1)) :=
    Classical.choice ((stage m).rise (high seven r)).choose_spec
  exact ⟨⟨stage,step,f⟩,c,tag,straight,hb,ha,hc,hd⟩

include seven in
theorem address_at {b : T} {n : ↥(Labels r b) → V4}
    {t : Members Q b → Tile n} (labels : ∀ u, (t u).label = label r u)
    (j : Members Q b) (σ : Equiv.Perm Idx) :
    ∃ (w : Tower Q) (A : w.Address ↥(Labels r b)) (θ : Equiv.Perm Idx),
      θ 0 = σ 0 ∧ θ 1 = σ 1 ∧ A.Aligned t j θ ∧ OnLift t (A.pole true) (A.pole false) A.flow := by
  let τ := r.σ ((Component.mark Q).label j.val)
  obtain ⟨w,c,tag,straight,ha,hb,hc,hd⟩ :=
    seeded seven r j.val (τ (σ 0)) (τ (σ 1)) (τ.injective.ne (σ.injective.ne (by decide)))
  have eq : w.componentRoot = b := (w.sameRoot seven r 0 c).symm.trans
    ((congrArg idx tag).trans j.property)
  subst b
  let A := w.address seven r
  have cj : w.chamber seven r 0 c = j := Subtype.ext tag
  have h (i : Idx) : (t j).label i = A.code 0 (c.val (τ i)) := by
    rw [labels]
    apply Subtype.ext
    change vertexOf _ j.val (τ i) = (w.stage 0).liftVertex (c.val (τ i))
    rw [← straight,Stage.liftVertex_verts,tag]
  have mem (i : Idx) : w.start.order i ∈ Set.range c.val := by
    fin_cases i
    · exact ⟨_,hb.symm⟩
    · exact ⟨_,ha.symm⟩
    · exact hc
    exact hd
  choose v hv using fun i => w.read_label seven r 0 c _ (mem i)
  rw [cj] at hv
  have hv' (i) : (t j).label (v i) = A.code 0 (w.start.order i) := by
    rw [labels]
    exact hv _
  let f (i : Idx) := v (Equiv.swap 0 1 i)
  have he : Function.Injective f := by
    intro i k e
    apply (Equiv.swap (0:Idx) 1).injective
    apply w.start.order_inj
    apply (A.code 0).injective
    rw [← hv',← hv']
    exact congrArg (t j).label e
  let θ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp he)
  have ep : (t j).label (θ 0) = A.pole true := hv' 1
  have eq : (t j).label (θ 1) = A.pole false := hv' 0
  refine ⟨w,A,θ,(t j).inj (ep.trans ?_), (t j).inj (eq.trans ?_),
    ⟨ep,eq,(hv' 2).trans A.first_term.symm,(hv' 3).trans A.last_term.symm⟩,
    w.onLift seven r labels _ _⟩
  · rw [h,Address.pole,ha]
  rw [h,Address.pole,hb]

namespace Address
variable {w : Tower Q} (A : w.Address V)

theorem angular_limit : A.massLimit none Astar := A.square _ angular_budget

theorem radial_limit (s : Bool) : A.massLimit (some s.toNat) Rstar :=
  A.square _ (radial_budget s)
end Address
end CFMPA.Quant.Physical.Tower
