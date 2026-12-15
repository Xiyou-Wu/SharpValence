import Lean_Code.Proofs.Sharp.Developed
import Lean_Code.Interfaces.TargetWinding
import Lean_Code.Interfaces.Marked
import Lean_Code.Proofs.Sharp.Boundary
import Lean_Code.Proofs.Descent.ChamberAtlas

/-! R2 §3 and §7. For an arbitrary indicated metric on the original
manifold, the chart hypotheses also give the edge-return condition. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Spec CFMP7.Kernel CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
variable {T Y : Type} [Fintype T] [Nonempty T] (P : Pairing T) [MetricSpace Y]
    (f : FixedCore P ≃ₜ Y)

theorem rim_nonempty : (f '' boundary (standard_compatible P)).Nonempty := by
  let t : T := Classical.ofNonempty
  have hh := (Sharp.connected_tiled (standard_compatible P) true (t,0)).nonempty
  obtain ⟨z,u,h,rfl⟩ := hh
  exact ⟨_,_,(point_boundary (standard_compatible P) t u).mpr ⟨_,h rfl⟩,rfl⟩

theorem chart_noReturn (ch : ∀ y, LocalChart (f '' boundary (standard_compatible P)) y) :
    Review.NoReturn P := by
  apply Review.noReturn_of_manifold
  intro x
  exact Review.chart_pull f (fun u => f.injective.mem_set_image) x (Sharp.from_local_chart (ch _))

include f in
theorem chart_connected [ConnectedSpace Y] : Volume.FaceConnected P := by
  have h := isConnected_range f.symm.continuous
  rw [Set.range_eq_univ.mpr f.symm.surjective] at h
  haveI : PreconnectedSpace (FixedCore P) := ⟨h.isPreconnected⟩
  exact (PathMetric.core_preconnected_iff P).mp inferInstance

def DevelopmentData (bd : Set Y) : Prop :=
  ∃ W : Type, ∃ n : W → V4, ∃ p : wallRegion n → Y,
    WallNormals n ∧ IsCoveringMap p ∧ Function.Surjective p ∧
    (∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      Real.cosh (dist (p y) (p z)) = -lorentz y.val.val z.val.val) ∧
    (∀ x, p x ∈ bd ↔ ∃ w, x.val ∈ plane (n w))

def from_chart_data (hi : Intrinsic Y) {W : Type} {n : W → V4} {p : wallRegion n → Y}
    (hn : WallNormals n) (hp : IsCoveringMap p) (onto : Function.Surjective p)
    (met : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      Real.cosh (dist (p y) (p z)) = -lorentz y.val.val z.val.val) : MetricTarget P :=
  ⟨Y,inferInstance,hi,f,W,n,p,hn,hp,onto,by
    intro x
    obtain ⟨U,hU,H⟩ := met x
    filter_upwards [hU] with y hy
    exact H x (mem_of_mem_nhds hU) y hy⟩

theorem chart_develop [ConnectedSpace Y]
    (ch : ∀ y, LocalChart (f '' boundary (standard_compatible P)) y) :
    DevelopmentData (f '' boundary (standard_compatible P)) := by
  letI := glued_compact (standard_compatible P)
  letI := f.compactSpace
  exact Development.developed (rim_nonempty P f) ch

theorem chart_straighten [ConnectedSpace Y] (s : Seven P) (hi : Intrinsic Y)
    (ch : ∀ y, LocalChart (f '' boundary (standard_compatible P)) y)
    :
    ∃ L, Geometry P L ∧ (∀ K, Equations P K → K = L) ∧
      ∃ h : Closed P (Real.cosh ∘ L),
        let c := gramOf_compatible (edgeMap P) _ h.pos
        ∃ d : MetricSpace (Glued c),
          metricTopology d = (inferInstance : TopologicalSpace (Glued c)) ∧ LocalPieces c d ∧
          (letI := d
           CompleteSpace (Glued c) ∧ FiniteVolume (Glued c) ∧
             (∀ x, LocalChart (boundary c) x) ∧ Intrinsic (Glued c)) ∧
          ∃ W : Type, ∃ n : W → V4, ∃ p : wallRegion n → Y, ∃ hn : WallNormals n,
            IsCoveringMap p ∧ Function.Surjective p ∧
            (∀ x, p x ∈ f '' boundary (standard_compatible P) ↔ ∃ w, x.val ∈ plane (n w)) ∧
            (∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
              Real.cosh (dist (p y) (p z)) = -lorentz y.val.val z.val.val) ∧
            ∃ F : Glued c ≃ₜ Y,
              (∀ x y, dist (F x) (F y) = @dist _ d.toDist x y) ∧
              Nonempty ((⟨(fixedCoreHomeomorph c).trans f,
                ((fixedCoreHomeomorph c).trans f).continuous⟩ : C(Glued c,Y)).HomotopyWith
                ⟨F,F.continuous⟩ (fun a => MapsTo a (boundary c)
                  (f '' boundary (standard_compatible P)))) ∧
              ∀ t, StraightImages hn p _ (((fixedCoreHomeomorph c).trans f) ∘ point c t)
                (F ∘ point c t) := by
  obtain ⟨W,n,p,hn,hp,onto,met,bd⟩ := chart_develop P f ch
  obtain ⟨L,geo,hL,H,d,ht,lp,chart,_,goal⟩ :=
    turn_marking P (chart_connected P f) (chart_noReturn P f ch) s
  exact ⟨L,geo,hL,H,d,ht,lp,chart,W,n,p,hn,hp,onto,bd,met,
    goal (from_chart_data P f hi hn hp onto met)⟩

end CFMPA.Descent.Marking
