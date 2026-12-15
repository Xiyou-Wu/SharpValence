import Lean_Code.Proofs.ChartTarget

/-! R2 §§3–7. The input is a metric on the given marked space, specified
only by its intrinsic distance and local hyperbolic charts. Development,
the ordinary metric, the positive orders and real turns are conclusions. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima CFMPA.Quant.Axis CFMPA.Sharp CFMP7.Winding MetricTarget
variable {T Y : Type} [Fintype T] [Nonempty T] (P : Pairing T) [MetricSpace Y]
    (f : FixedCore P ≃ₜ Y)

set_option maxHeartbeats 1500000 in
theorem chart_turns [ConnectedSpace Y] (sev : Seven P) (hi : Intrinsic Y)
    (ch : ∀ y, LocalChart (f '' boundary (standard_compatible P)) y) :
    ∃ L, Geometry P L ∧ (∀ K, Equations P K → K = L) ∧
      ∃ s : Closed P (Real.cosh ∘ L),
        let c := gramOf_compatible (edgeMap P) _ s.pos
        ∃ d : MetricSpace (Glued c), ∃ W : Type, ∃ n : W → V4, ∃ p : wallRegion n → Y,
          ∃ hn : WallNormals n, IsCoveringMap p ∧ Function.Surjective p ∧
          (∀ x, p x ∈ f '' boundary (standard_compatible P) ↔ ∃ w, x.val ∈ plane (n w)) ∧
          (∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
            Real.cosh (dist (p y) (p z)) = -lorentz y.val.val z.val.val) ∧
          ∃ F : Glued c ≃ₜ Y,
            (∀ x y, dist (F x) (F y) = @dist _ d.toDist x y) ∧
            Nonempty ((⟨(fixedCoreHomeomorph c).trans f,
              ((fixedCoreHomeomorph c).trans f).continuous⟩ : C(Glued c,Y)).HomotopyWith
              ⟨F,F.continuous⟩ (fun a => MapsTo a (boundary c)
                (f '' boundary (standard_compatible P)))) ∧
            ∃ C : Kojima.Chamber c d n (F.symm ∘ p),
              let lift := fun t (h : Piece standard → wallRegion n) =>
                Continuous h ∧ ∀ z, p (h z) = f (point (standard_compatible P) t z)
              (∀ t, ∃ h, lift t h) ∧
              ∀ h : SlotAt T → Piece standard → wallRegion n, (∀ u, lift u.1 (h u)) →
              ∃ x : SlotAt T → BlockLift c (F.symm ∘ p),
                (∀ u, (x u).base = u.1 ∧
                  let b := C.tile (x u)
                  Ordinary b.A ∧
                  (∀ z i, (h u z).val ∈ plane (n (b.label i)) ↔ row standard z.val i = 0) ∧
                  (∀ i j (ne : i ≠ j),
                    Foot hypDist (plane (n (b.label i))) (plane (n (b.label j)))
                      (foot hn b ne) (foot hn b ne.symm) ∧
                    hypDist (foot hn b ne) (foot hn b ne.symm) = L ((edgeMap P).read u.1 i j) ∧
                    -lorentz (n (b.label i)) (n (b.label j)) =
                      Real.cosh (L ((edgeMap P).read u.1 i j))) ∧
                  (∀ i j k (hij : i ≠ j) (hik : i ≠ k), j ≠ k →
                    foot hn b hij ≠ foot hn b hik) ∧
                  ∀ a : Equiv.Perm Idx, ∀ ω, RealTurn C.tile (x u) a ω →
                    |ω| = dihedral P (Real.cosh ∘ L) (u.1,Glue.index (a 0) (a 1)) ∧
                    |ω| < 21331/6800 ∧ (21331:ℝ)/6800 < Real.pi) ∧
                (∃ (a : SlotAt T → Equiv.Perm Idx) (ω : SlotAt T → ℝ),
                  (∀ u, Glue.index (a u 0) (a u 1) = u.2 ∧ RealTurn C.tile (x u) (a u) (ω u)) ∧
                  ∀ e, ∑ u ∈ slots P e, ω u = 2*Real.pi) ∧
                ∀ (a : SlotAt T → Equiv.Perm Idx) (ω : SlotAt T → ℝ) (e : Edge P),
                  (∀ u ∈ slots P e, Glue.index (a u 0) (a u 1) = u.2) →
                  (∀ u ∈ slots P e, RealTurn C.tile (x u) (a u) (ω u)) →
                  (∑ u ∈ slots P e, ω u = 2*Real.pi) →
                  ∀ u ∈ slots P e, 0 < ω u ∧ ω u < 21331/6800 ∧
                    ω u = dihedral P (Real.cosh ∘ L) u ∧
                    tileDet (C.tile (x u)) (a u) < 0 ∧
                    PositiveTurn C.tile (x u) (a u) (ω u) ∧
                    ObservedTurn hn C.tile (x u) (a u) (ω u) := by
  obtain ⟨W,n,p,hn,hp,onto,met,bd⟩ := chart_develop P f ch
  let M := from_chart_data P f hi hn hp onto met
  have o := chart_noReturn P f ch
  obtain ⟨L,geo,hL,s,d,_,targets⟩ := target_turns P (chart_connected P f) o sev
  obtain ⟨F,hF,hom,C,b⟩ := targets M
  refine ⟨L,geo,hL,s,d,W,n,p,hn,hp,onto,bd,met,F,hF,hom,C,fun t => (b t).1,fun h hh => ?_⟩
  choose x hx using fun u : SlotAt T => (b u.1).2 (h u) (hh u)
  have he (u) := (hx u).2.2.2.2.2
  refine ⟨x,?_,?_,?_⟩
  · intro u
    refine ⟨(hx u).1,(hx u).2.2.1,(hx u).2.1,(hx u).2.2.2.1,(hx u).2.2.2.2.1,?_⟩
    intro a ω hw
    have H := (M.unsigned (s := s) C hw).1
    rw [(hx u).1] at H
    exact ⟨H,H.trans_lt (Quant.Physical.Tower.turnbound P o sev geo _).1,
      (Quant.Physical.Tower.turnbound P o sev geo u).2⟩
  · choose a ha using fun u => (he u).1 u.2
    refine ⟨a,dihedral P (Real.cosh ∘ L),fun u => ⟨(ha u).1,?_⟩,s.turns⟩
    have H := real_of_positive ((he u).2 (a u) (ha u).2).1
    rwa [(ha u).1,Prod.mk.eta] at H
  intro a ω e hh' ht hw u hu
  obtain ⟨hd,hpos,hω,pos⟩ := (M.one_positive (s := s) C o sev geo x a ω e
    (fun z _ => (hx z).1) hh' ht).mp hw u hu
  have obs := ((he u).2 (a u) hd).2
  rw [hh' u hu,Prod.mk.eta,← hω] at obs
  exact ⟨hpos,hω.trans_lt (Quant.Physical.Tower.turnbound P o sev geo _).1,hω,hd,pos,obs⟩

end CFMPA.Descent.Marking
#print axioms CFMPA.Descent.Marking.chart_turns
