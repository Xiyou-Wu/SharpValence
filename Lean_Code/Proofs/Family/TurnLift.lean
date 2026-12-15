import Lean_Code.Proofs.Family.ObserverWindow
import Lean_Code.Proofs.Global.Detour

/-! R2 Proposition turn:lift. In the actual lifted complex, every
finite forbidden window has an outer detour tree. For every observer
all sufficiently late stages have completed paths. Every such path has
the same real variation, and the ring winds once. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMP7.Assembly CFMPA.Descent.Actual CFMPA.Sharp Filter Topology
open scoped unitInterval Classical
variable {W J T : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

theorem turn_lift [Fintype T] [Nonempty T] (P : Pairing T)
    (h : Review.NoReturn P) (seven : Seven P) :
    ∃ (L : Spec.Edge P → ℝ) (Q : Flags.Pairing (T × ℤˣ))
      (r : Relabel (Cover.Q P) (Glue.pairing Q)),
    Geometry P L ∧ Nonempty (Growing r) ∧ ∀ e : E Q,
      let m := Component.mark Q
      let k := degree (Cover.Q P) (m.down r e)
      ∃ (n : ↥(Labels r (component e)) → V4) (t : Members Q (component e) → Tile n)
        (A B : ↥(Labels r (component e))) (C : ℕ → ↥(Labels r (component e)))
        (Ω : Fin k → ℝ),
        (∀ j, (t j).label = label r j) ∧
        (∀ i, m.slot r (visit r e i).val (m.order r e i).val.2 = e) ∧
        (∀ i : Fin k, ∃ a : Equiv.Perm Idx,
          Glue.index (a 0) (a 1) = (m.order r e i).val.2 ∧
          tileDet (t (visit r e i)) a < 0 ∧
          (t (visit r e i)).label (a 0) = A ∧
          (t (visit r e i)).label (a 1) = B ∧
          (t (visit r e i)).label (a 2) = C i ∧
          (t (visit r e i)).label (a 3) = C (i.val+1)) ∧
        (∀ i, 0 < Ω i ∧ Ω i < 21331/6800 ∧
          Ω i = dihedral P (cosh ∘ L) ((base (visit r e i)).1,(m.order r e i).val.2)) ∧
        (∑ i, Ω i = 2*π) ∧
        (∀ p : Poles n A B, ∀ i : Fin k, Ω i = (p.z (C (i.val+1)) / p.z (C i)).arg) ∧
        ∃ R : TurnRing t A B C Ω,
          (∀ s : Growing r, LateTurn R (window s (component e))) ∧
          (∀ D : ℕ → Set (Members Q (component e)), (∀ l, (D l).Finite) →
            (∀ j, ∀ᶠ l in atTop, j ∈ D l) → LateTurn R D) := by
  obtain ⟨L,Q,r,geo,all⟩ := actual_ring P h seven
  have sev := Cover.seven P seven
  refine ⟨L,Q,r,geo,⟨CFMP7.Assembly.Actual.tower sev r⟩,fun e => ?_⟩
  let k := degree (Cover.Q P) ((Component.mark Q).down r e)
  obtain ⟨n,t,A,B,C,Ω,hl,slots,cycle,hw,R⟩ := all e
  have late (D : ℕ → Set (Members Q (component e))) (hf : ∀ l, (D l).Finite)
      (hs : ∀ j, ∀ᶠ l in atTop, j ∈ D l) : LateTurn R D := by
    refine late_turn R D hs ?_
    intro l i
    obtain ⟨a,_,_,hA,hB,hC,hD⟩ := cycle i
    rw [← hA,← hB,← hC,← hD]
    exact outer_tree r sev t hl (visit r e i) a _ (hf l)
  exact ⟨n,t,A,B,C,Ω,hl,slots,cycle,hw,R.2.2.2.1,fun p i => (R.2.2.2.2.2 p i).symm,
    R,fun s => late _ (window_finite s _) (window_seen s _),late⟩

end CFMPA.Quant.Axis.Poles
#print axioms CFMPA.Quant.Axis.Poles.turn_lift
