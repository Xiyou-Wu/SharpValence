import Lean_Code.Interfaces.TargetTree

/-! R2 Theorem turnbound and Proposition turn:positive in an arbitrary
marked metric target. The solution and the metric realizing it are
conclusions, independent of the target. -/
noncomputable section
namespace CFMPA.Descent.Marking.MetricTarget
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima CFMPA.Quant.Axis CFMPA.Sharp CFMP7.Winding
attribute [local instance] MetricTarget.metric
variable {V : Type} [Fintype V] [Nonempty V]

/-- For every finite exhaustion of the lifted blocks and every
interior observer, late completed views exist. All of them record the
same real turn. -/
def ObservedTurn {W J : Type} {n : W → V4} (hn : WallNormals n)
    (t : J → Tile n) (j : J) (a : Equiv.Perm Idx) (δ : ℝ) : Prop :=
  let v := (t j).label ∘ a
  ∀ p : Poles n (v 0) (v 1), ∀ o : H, p.Inside o →
    ∀ D : ℕ → Set J, (∀ l, (D l).Finite) → (∀ k, ∀ᶠ l in atTop, k ∈ D l) →
      ∀ᶠ l in atTop,
        let O := p.outer t hn (D l)
        (∃ γ : Path (p.z (v 2)) (p.z (v 3)), p.Viewed t O o (v 2) (v 3) γ) ∧
        ∀ γ : Path (p.z (v 2)) (p.z (v 3)), p.Viewed t O o (v 2) (v 3) γ →
          (∀ u, γ u ≠ 0) ∧ variation γ = δ

/-- Every lifted block of the original topological marking determines
the four planes, twelve feet, six positive turns and the same ordinary
hyperideal tetrahedron in every metric. The tiling is shared by all
the indicated blocks in the target. -/
theorem target_turns (P : Pairing V) (conn : Volume.FaceConnected P)
    (o : Review.NoReturn P) (sev : Seven P) :
    ∃ L, Geometry P L ∧ (∀ K, Equations P K → K = L) ∧
      ∃ s : Closed P (Real.cosh ∘ L),
        let c := gramOf_compatible (edgeMap P) _ s.pos
        ∃ d : MetricSpace (Glued c), Nonempty (MetricTarget P) ∧
          ∀ M : MetricTarget P, ∃ F : Glued c ≃ₜ M.Y,
            (∀ x y, dist (F x) (F y) = @dist _ d.toDist x y) ∧
            Nonempty ((⟨(fixedCoreHomeomorph c).trans M.homeo,
              ((fixedCoreHomeomorph c).trans M.homeo).continuous⟩ : C(Glued c,M.Y)).HomotopyWith
              ⟨F,F.continuous⟩ (fun a => MapsTo a (boundary c) M.rim)) ∧
            ∃ C : Kojima.Chamber c d M.n (F.symm ∘ M.π),
              ∀ t, (∃ h, M.Lift t h) ∧ ∀ h, M.Lift t h →
                ∃ x : BlockLift c (F.symm ∘ M.π), x.base = t ∧
                  (∀ z i, (h z).val ∈ plane (M.n ((C.tile x).label i)) ↔ row standard z.val i = 0) ∧
                  Ordinary (C.tile x).A ∧ M.Readings L t (C.tile x) ∧
                  (∀ i j k (hij : i ≠ j) (hik : i ≠ k), j ≠ k →
                    foot M.hn (C.tile x) hij ≠ foot M.hn (C.tile x) hik) ∧
                  (∀ i : Fin 6, ∃ a : Equiv.Perm Idx,
                    Glue.index (a 0) (a 1) = i ∧ tileDet (C.tile x) a < 0) ∧
                  ∀ a : Equiv.Perm Idx, tileDet (C.tile x) a < 0 →
                    let δ := dihedral P (Real.cosh ∘ L) (t,Glue.index (a 0) (a 1))
                    PositiveTurn C.tile x a δ ∧ ObservedTurn M.hn C.tile x a δ := by
  obtain ⟨L,geo,hL,s,d,ht,lp,⟨_,_,ch,dx⟩,ex,targets⟩ := turn_marking P conn o sev
  refine ⟨L,geo,hL,s,d,ex,fun M => ?_⟩
  obtain ⟨F,hF,hom,images⟩ := targets M
  have C := M.pull_metric ht dx ch lp s.ordinary F hF
  refine ⟨F,hF,hom,C,fun t => ?_⟩
  obtain ⟨e,all⟩ := M.original_lifts F C images t
  refine ⟨e,fun h hh => ?_⟩
  obtain ⟨x,hx,mark⟩ := all h hh
  subst t
  have ord : Ordinary (C.tile x).A := C.ordinary x.base
  refine ⟨x,rfl,mark,ord,M.readings geo (s := s) _ _ rfl,
    fun _ _ _ hij hik hjk => foot_distinct M.hn _ ord hij hik hjk,
    positive_order _ ord,fun a hd => ?_⟩
  have pos := M.turns_at (s := s) C o sev geo x a hd
  refine ⟨pos,?_⟩
  obtain ⟨G,_,_,_,_,_,_,_,all⟩ := pos
  intro p v hv D hf hs
  filter_upwards [(all p).2.2 v hv D hs] with l hl
  exact ⟨hl.1 (Poles.target_tree (s := s) C conn o sev x a (D l) (hf l)),hl.2⟩

end CFMPA.Descent.Marking.MetricTarget
#print axioms CFMPA.Descent.Marking.MetricTarget.target_turns
