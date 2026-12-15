import Lean_Code.Interfaces.Unsigned

/-! R2 Proposition turn:positive. Winding once determines the signs
on each individual edge, even if different slots use unrelated lifts
of their original topological tetrahedra. -/
noncomputable section
namespace CFMPA.Descent.Marking.MetricTarget
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima CFMPA.Quant.Axis CFMPA.Sharp CFMP7.Winding
attribute [local instance] MetricTarget.metric
variable {V : Type} [Fintype V] [Nonempty V]

theorem target_winding (P : Pairing V) (conn : Volume.FaceConnected P)
    (o : Review.NoReturn P) (sev : Seven P) :
    ∃ L, Geometry P L ∧ ∃ s : Closed P (Real.cosh ∘ L),
      let c := gramOf_compatible (edgeMap P) _ s.pos
      ∃ d : MetricSpace (Glued c), Nonempty (MetricTarget P) ∧
        ∀ M : MetricTarget P, ∃ F : Glued c ≃ₜ M.Y,
          (∀ x y, dist (F x) (F y) = @dist _ d.toDist x y) ∧
          ∃ C : Kojima.Chamber c d M.n (F.symm ∘ M.π),
            (∀ t, ∃ h, M.Lift t h) ∧
            ∀ h : SlotAt V → Piece standard → wallRegion M.n, (∀ u, M.Lift u.1 (h u)) →
              ∃ x : SlotAt V → BlockLift c (F.symm ∘ M.π),
                (∀ u, (x u).base = u.1 ∧ M.Readings L u.1 (C.tile (x u)) ∧
                  ∀ z i, (h u z).val ∈ plane (M.n ((C.tile (x u)).label i)) ↔
                    row standard z.val i = 0) ∧
                (∃ (a : SlotAt V → Equiv.Perm Idx) (ω : SlotAt V → ℝ),
                  (∀ u, Glue.index (a u 0) (a u 1) = u.2 ∧ RealTurn C.tile (x u) (a u) (ω u)) ∧
                  ∀ e, ∑ u ∈ slots P e, ω u = 2*Real.pi) ∧
                ∀ (a : SlotAt V → Equiv.Perm Idx) (ω : SlotAt V → ℝ) (e : Edge P),
                  (∀ u ∈ slots P e, Glue.index (a u 0) (a u 1) = u.2) →
                  (∀ u ∈ slots P e, RealTurn C.tile (x u) (a u) (ω u)) →
                  (∑ u ∈ slots P e, ω u = 2*Real.pi) →
                  ∀ u ∈ slots P e, 0 < ω u ∧ ω u < 21331/6800 ∧
                    ω u = dihedral P (Real.cosh ∘ L) u ∧
                    tileDet (C.tile (x u)) (a u) < 0 ∧
                    PositiveTurn C.tile (x u) (a u) (ω u) ∧
                    ObservedTurn M.hn C.tile (x u) (a u) (ω u) := by
  obtain ⟨L,geo,_,s,d,ex,targets⟩ := target_turns P conn o sev
  refine ⟨L,geo,s,d,ex,fun M => ?_⟩
  obtain ⟨F,hF,_,C,b⟩ := targets M
  refine ⟨F,hF,C,fun t => (b t).1,fun h hh => ?_⟩
  choose x hx using fun u : SlotAt V => (b u.1).2 (h u) (hh u)
  have he (u) := (hx u).2.2.2.2.2
  refine ⟨x,fun u => ⟨(hx u).1,(hx u).2.2.2.1,(hx u).2.1⟩,?_,?_⟩
  · choose a ha using fun u => (he u).1 u.2
    refine ⟨a,dihedral P (Real.cosh ∘ L),fun u => ⟨(ha u).1,?_⟩,s.turns⟩
    have H := real_of_positive ((he u).2 (a u) (ha u).2).1
    rwa [(ha u).1,Prod.mk.eta] at H
  intro a ω e hi ht hw u hu
  obtain ⟨hd,hp,hω,pos⟩ := (M.one_positive (s := s) C o sev geo x a ω e
    (fun z _ => (hx z).1) hi ht).mp hw u hu
  have hh' := ((he u).2 (a u) hd).2
  rw [hi u hu,Prod.mk.eta,← hω] at hh'
  exact ⟨hp,hω.trans_lt (Quant.Physical.Tower.turnbound P o sev geo _).1,hω,hd,pos,hh'⟩

end CFMPA.Descent.Marking.MetricTarget
#print axioms CFMPA.Descent.Marking.MetricTarget.target_winding
