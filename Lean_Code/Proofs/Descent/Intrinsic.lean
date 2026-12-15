import Lean_Code.Proofs.Descent.PathMetric
import Lean_Code.MainTheorem

/-! R2 1831–1851. Replace the auxiliary locally hyperbolic distance
by the intrinsic distance, retaining each given marked piece and the
identification of the boundary. -/
noncomputable section
namespace CFMPA.Descent.PathMetric
open CFMP7 CFMP7.Spec CFMP7.Realization Metric
open scoped unitInterval

section Local
variable {X : Type} [MetricSpace X] [PreconnectedSpace X] (g : LocallyGeodesic X)

theorem intrinsic : @Marking.Intrinsic X (metric g) := by
  intro x y ε he
  obtain ⟨L,hL,hb⟩ := exists_lt_of_csInf_lt (reach g x y)
    (show d x y < d x y + ε from lt_add_of_pos_right _ he)
  obtain ⟨hl,γ,hx,hy,h⟩ := hL
  let f (s : I) := γ (L * s.val)
  have bd (s t : I) (hst : s ≤ t) :
      d (f s) (f t) ≤ L * (t.val - s.val) := by
    rw [mul_sub]
    apply d_le
    exact subpath h (mul_nonneg hl s.property.1) (mul_le_mul_of_nonneg_left hst hl)
      (mul_le_of_le_one_right hl t.property.2)
  have co : Continuous f := by
    have H (s t : I) : dist (f s) (f t) ≤ L * dist s t := by
      rw [Subtype.dist_eq,Real.dist_eq]
      apply (le_d g _ _).trans
      rcases le_total s t with hst|hts
      · rw [abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from hst)),neg_sub]
        exact bd _ _ hst
      · rw [abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from hts))]
        have hh : d (f s) (f t) = d (f t) (f s) :=
          congrArg sInf (Set.ext fun _ => ⟨reverse,reverse⟩)
        rw [hh]
        exact bd _ _ hts
    have lip : LipschitzWith ⟨L,hl⟩ f := lipschitzWith_iff_dist_le_mul.mpr H
    exact lip.continuous
  let p : Path x y := ⟨⟨f,co⟩,by simp [f,hx],by simp [f,hy]⟩
  refine ⟨p,fun s t hst => ?_⟩
  exact (bd s t hst).trans (mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr (show s.val ≤ t.val from hst)))

theorem retain_chart {D : Set X} {x : X} (c : LocalChart D x) :
    @LocalChart X (metric g) D x := by
  obtain ⟨a,φ,ha,hx,bij,bd,eq⟩ := c
  obtain ⟨R,hR,nearby⟩ := near g x
  let r := min a R
  have hr : 0 < r := lt_min ha hR
  have hra : r ≤ a := min_le_left _ _
  have sub : ball x r ⊆ ball x a := ball_subset_ball hra
  have subR : ball x r ⊆ ball x R := ball_subset_ball (min_le_right _ _)
  have idball : {z | d z x < r} = ball x r := by
    ext z
    constructor
    · exact fun hz => mem_ball.mpr ((le_d g _ _).trans_lt hz)
    · intro hz
      exact (nearby _ (subR hz) _ (mem_ball_self hR)).trans_lt (mem_ball.mp hz)
  have small (z : X) (hz : z ∈ ball x a) : z ∈ ball x r ↔ φ z 0 < Real.cosh r := by
    have he := eq z hz x (mem_ball_self ha)
    rw [hx] at he
    simp [lorentz] at he
    rw [mem_ball,← CFMP7.Descent.cosh_lt dist_nonneg hr.le,he]
  refine ⟨r,φ,hr,hx,?_,?_,?_⟩
  · change Set.BijOn φ {z | d z x < r} _
    rw [idball]
    refine ⟨?_,bij.injOn.mono sub,?_⟩
    · intro z hz
      obtain ⟨hu,h0,_,half⟩ := bij.mapsTo (sub hz)
      exact ⟨hu,h0,(small _ (sub hz)).mp hz,half⟩
    · intro u hu
      have le : Real.cosh r ≤ Real.cosh a := by
        by_contra! hlt
        exact hra.not_gt ((CFMP7.Descent.cosh_lt ha.le hr.le).mp hlt)
      obtain ⟨z,hz,he⟩ := bij.surjOn (show u ∈ modelBall (x ∈ D) a from
        ⟨hu.1,hu.2.1,hu.2.2.1.trans_le le,hu.2.2.2⟩)
      exact ⟨z,(small z hz).mpr (by rw [he]; exact hu.2.2.1),he⟩
  · intro y hy
    exact bd _ (sub (idball ▸ (show y ∈ {z | d z x < r} from hy)))
  · intro y hy z hz
    have hy' : y ∈ ball x r := idball ▸ (show y ∈ {z | d z x < r} from hy)
    have hz' : z ∈ ball x r := idball ▸ (show z ∈ {z | d z x < r} from hz)
    exact (congrArg Real.cosh (nearby _ (subR hy') _ (subR hz'))).trans (eq _ (sub hy') _ (sub hz'))

end Local

section Quotient
variable {T : Type} {P : Pairing T} {A : T → Realization.Gram}

def IntrinsicAtlas (p : Compatible P A) : Prop :=
  ∃ m : MetricSpace (Glued p), metricTopology m = (inferInstance : TopologicalSpace (Glued p)) ∧
    LocalPieces p m ∧ (letI := m
                       CompleteSpace (Glued p) ∧ FiniteVolume (Glued p) ∧
                       (∀ x, LocalChart (boundary p) x) ∧ Marking.Intrinsic (Glued p))

theorem upgrade (p : Compatible P A) [PreconnectedSpace (Glued p)] [Finite T]
    (h : Atlas p) : IntrinsicAtlas p := by
  obtain ⟨m,top,pieces,_,_,charts⟩ := h
  have cont₀ : ∀ t, Continuous (point p t) := fun _ => continuous_quot_mk.comp continuous_sigmaMk
  have pc : @PreconnectedSpace (Glued p) (metricTopology m) := by rw [top]; infer_instance
  have cp : @CompactSpace (Glued p) (metricTopology m) := by rw [top]; exact glued_compact p
  letI := m
  letI : TopologicalSpace (Glued p) := metricTopology m
  haveI : PreconnectedSpace (Glued p) := pc
  haveI : CompactSpace (Glued p) := cp
  have g : LocallyGeodesic (Glued p) := fun x => chart (charts x)
  have hc := fun x => retain_chart g (charts x)
  refine ⟨metric g,top,?_,?_⟩
  · intro t x
    obtain ⟨U,hu,hx,law⟩ := pieces t x
    obtain ⟨r,hr,nearby⟩ := near g (point p t x)
    have cont : Continuous (point p t) := by
      change @Continuous _ _ _ (metricTopology m) _
      rw [top]
      exact cont₀ t
    refine ⟨U ∩ (point p t ⁻¹' ball (point p t x) r),hu.inter (isOpen_ball.preimage cont),
      ⟨hx,mem_ball_self hr⟩,?_⟩
    intro y hy z hz
    exact (congrArg Real.cosh (nearby _ hy.2 _ hz.2)).trans (law _ hy.1 _ hz.1)
  · have ins := intrinsic g
    letI := metric g
    exact ⟨inferInstance,CFMP7.Descent.finite_volume hc,hc,ins⟩

theorem main_intrinsic [Fintype T] [Nonempty T] (R : Pairing T)
    [PreconnectedSpace (Kernel.FixedCore R)] (h : Review.NoReturn R) (d : Seven R) :
    ∃ L, Geometry R L ∧ (∀ K, Equations R K → K = L) ∧
      ∃ s : Closed R (Real.cosh ∘ L),
        IntrinsicAtlas (gramOf_compatible (edgeMap R) _ s.pos) := by
  obtain ⟨L,geo,u⟩ := CFMPA.main R h d
  refine ⟨L,geo,u,?_⟩
  obtain ⟨_,s,_,a⟩ := geo
  let c := gramOf_compatible (edgeMap R) _ s.pos
  haveI : PreconnectedSpace (Glued c) :=
    (Kernel.fixedCoreHomeomorph c).symm.surjective.denseRange.preconnectedSpace
      (Kernel.fixedCoreHomeomorph c).symm.continuous
  exact ⟨s,upgrade c a⟩

end Quotient
end CFMPA.Descent.PathMetric
