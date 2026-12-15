import Lean_Code.Proofs.Local.WordSpace
import Lean_Code.Proofs.Local.Lift

/-! R2 §12. Deck transformations move any two points in one fiber
to one another and preserve full hyperbolic distance. -/
noncomputable section
namespace CFMPA.Family.Deck
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMPA.Kojima
variable {W : Type} {n : W → V4} {X : Type} [TopologicalSpace X]

theorem transitive {p : wallRegion n → X} (hp : IsCoveringMap p) (x y : wallRegion n)
    (he : p x = p y) :
    ∃ a : wallRegion n ≃ₜ wallRegion n, (∀ z, p (a z) = p z) ∧ a x = y := by
  obtain ⟨g,cg,pg,eg⟩ := lift_map hp hp.continuous x y he
  obtain ⟨f,cf,pf,ef⟩ := lift_map hp hp.continuous y x he.symm
  letI := connected_wall x
  refine ⟨⟨⟨g,f,?_,?_⟩,cg,cf⟩,pg,eg⟩
  · exact congrFun (hp.eq_of_comp_eq (cf.comp cg) continuous_id
      (funext fun z => by simp [pf,pg]) x (by simp [eg,ef]))
  · exact congrFun (hp.eq_of_comp_eq (cg.comp cf) continuous_id
      (funext fun z => by simp [pf,pg]) y (by simp [eg,ef]))

variable {U : Type} {P : Pairing U} {A : U → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}
  (S : Kojima.Model c d)

theorem nonexpand (a : wallRegion S.n ≃ₜ wallRegion S.n)
    (ha : ∀ z, S.π (a z) = S.π z) (x y : wallRegion S.n) :
    hypDist (a x).val (a y).val ≤ hypDist x.val y.val := by
  apply distance_le a _ x y
  intro u
  filter_upwards [S.proj.radial u,(a.continuous.tendsto u).eventually
    (S.proj.radial (a u))] with v hv hg
  rw [ha,ha] at hg
  exact congrArg Hyperbolic.invCosh (hg.symm.trans hv)

theorem isometry (a : wallRegion S.n ≃ₜ wallRegion S.n)
    (ha : ∀ z, S.π (a z) = S.π z) (x y : wallRegion S.n) :
    hypDist (a x).val (a y).val = hypDist x.val y.val := by
  have inv (z) : S.π (a.symm z) = S.π z := by simpa using (ha (a.symm z)).symm
  exact le_antisymm (nonexpand S a ha x y) (by simpa using nonexpand S a.symm inv (a x) (a y))

variable {U' : Type} {P' : Pairing U'} {A' : U' → Realization.Gram}
  {c' : Compatible P' A'} {d' : MetricSpace (Glued c')}
  (T : Kojima.Model c' d') (f : Glued c ≃ₜ Glued c')
  (g : wallRegion S.n ≃ₜ wallRegion T.n) (pg : ∀ a, T.π (g a) = f (S.π a))

include pg in
theorem pair_move (x y u : wallRegion S.n) (h : S.π x = S.π u) :
    ∃ v : wallRegion S.n, hypDist x.val y.val = hypDist u.val v.val ∧
      hypDist (g x).val (g y).val = hypDist (g u).val (g v).val := by
  obtain ⟨a,ha,rfl⟩ := transitive S.proj.cover x u h
  let b := (g.symm.trans a).trans g
  have hb (z) : T.π (b z) = T.π z := by
    change T.π (g (a (g.symm z))) = _
    rw [pg,ha,← pg,Homeomorph.apply_symm_apply]
  refine ⟨a y,(isometry S a ha x y).symm,?_⟩
  simpa [b] using (isometry T b hb (g x) (g y)).symm

end CFMPA.Family.Deck
