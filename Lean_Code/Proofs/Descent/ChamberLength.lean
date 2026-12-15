import Lean_Code.Proofs.Descent.TurnMarking
import Lean_Code.Proofs.Sharp.Feet

/-! R2 §3 lines 395–426. Work with arbitrary lifts of the original
topological cells in the given §3 metric. Their walls determine the
same edge lengths as the angle equations. The bound on their diameters
concerns the original lifted cells, before straightening. -/
noncomputable section
namespace CFMPA.Descent.Marking.MetricTarget
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
variable {V : Type} {P : Pairing V} (M : MetricTarget P)

def rim : Set M.Y := M.homeo '' boundary (standard_compatible P)

def Lift (t : V) (f : Piece standard → wallRegion M.n) : Prop :=
  Continuous f ∧ ∀ z, M.π (f z) = M.homeo (point (standard_compatible P) t z)

variable [Fintype V]

theorem bounded_cells : ∃ D : ℝ, 0 < D ∧ ∀ t, ∀ f : Piece standard → wallRegion M.n,
    M.Lift t f → ∀ x y, hypDist (f x).val (f y).val ≤ D := by
  letI := M.metric
  have one (t) : ∃ C : ℝ, ∀ f : Piece standard → wallRegion M.n, M.Lift t f →
      ∀ x y, hypDist (f x).val (f y).val ≤ C := by
    by_cases h : ∃ f, M.Lift t f
    · obtain ⟨f,cf,pf⟩ := h
      have cg := Family.Deck.inducing.continuous.comp cf
      obtain ⟨C,hC⟩ := (isCompact_range ((cg.comp (continuous_fst (Y := Piece standard))).dist
        (cg.comp continuous_snd))).bddAbove
      refine ⟨C,?_⟩
      intro k hk x y
      obtain ⟨a,ha,ea⟩ := Family.Deck.transitive M.cover (f x) (k x)
        ((pf x).trans (hk.2 x).symm)
      haveI : PreconnectedSpace (Piece standard) :=
        Subtype.preconnectedSpace (PathMetric.block_convex _).isPreconnected
      have he : a ∘ f = k := M.cover.eq_of_comp_eq (a.continuous.comp cf) hk.1
        (funext fun z => (ha _).trans ((pf z).trans (hk.2 z).symm)) x ea
      rw [← he,Function.comp_apply,Function.comp_apply,M.chamber.deck a ha]
      exact hC ⟨(x,y),rfl⟩
    exact ⟨1,fun f hf => (h ⟨f,hf⟩).elim⟩
  choose C hC using one
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  exact ⟨max D 1,lt_of_lt_of_le one_pos (le_max_right _ _),
    fun t f hf x y => (hC t f hf x y).trans ((hD ⟨t,rfl⟩).trans (le_max_left _ _))⟩

theorem collar : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → ∀ x ∈ plane (M.n i), ∀ y ∈ plane (M.n j),
    δ ≤ hypDist x y := by
  letI := M.metric
  letI := glued_compact (standard_compatible P)
  letI := M.homeo.compactSpace
  exact Chamber.collar M.hn M.cover M.onto M.radial

variable [Nonempty V] (conn : Volume.FaceConnected P) (o : Review.NoReturn P) (sev : Seven P)

include conn o sev in
theorem boundary_iff (y : wallRegion M.n) :
    M.π y ∈ M.rim ↔ ∃ i, y.val ∈ plane (M.n i) := by
  letI := M.metric
  obtain ⟨L,geo,_,s,d,_,lp,_⟩ := PathMetric.intrinsic_of_faces P conn o sev
  obtain ⟨S⟩ := Family.Weak.full_model P conn o sev geo s.pos d lp
  let c := gramOf_compatible (edgeMap P) _ s.pos
  let e := (fixedCoreHomeomorph c).trans M.homeo
  obtain ⟨a,_,_,_⟩ := tile_of S Classical.ofNonempty
  let x := blockLift S.hn a (PathMetric.sample a.A)
  obtain ⟨g,pg⟩ := lift_homeo S.proj.cover M.cover M.onto e x
  obtain ⟨l,hl⟩ := Review.Walls.permute_all S.hn M.hn g
  obtain ⟨z,rfl⟩ := g.surjective y
  rw [pg]
  change fixedCoreHomeomorph c (S.π z) ∈ M.homeo ⁻¹' (M.homeo '' boundary _) ↔ _
  rw [Set.preimage_image_eq _ M.homeo.injective,
    show fixedCoreHomeomorph c = gluedHomeomorph c (standard_compatible P) from rfl,
    Marking.boundary_iff,lift_boundary]
  exact ⟨fun ⟨i,hi⟩ => ⟨_,(hl i z).mp hi⟩,fun ⟨i,hi⟩ =>
    ⟨l.symm i,(hl _ z).mpr (by rwa [l.apply_symm_apply])⟩⟩

/-- The feet are the actual endpoints of the realized edge. -/
def Readings (L : Edge P → ℝ) (t : V) (b : Tile M.n) : Prop :=
  ∀ i j (ne : i ≠ j),
    Foot hypDist (plane (M.n (b.label i))) (plane (M.n (b.label j)))
      (Sharp.foot M.hn b ne) (Sharp.foot M.hn b ne.symm) ∧
    hypDist (Sharp.foot M.hn b ne) (Sharp.foot M.hn b ne.symm) = L ((edgeMap P).read t i j) ∧
    -lorentz (M.n (b.label i)) (M.n (b.label j)) = Real.cosh (L ((edgeMap P).read t i j))

omit [Nonempty V] in
theorem readings {L : Edge P → ℝ} (g : Geometry P L) {s : Closed P (Real.cosh ∘ L)}
    (t : V) (b : Tile M.n) (hb : b.A = gramOf (edgeMap P) _ s.pos t) : M.Readings L t b := by
  intro i j ne
  have he : -lorentz (M.n (b.label i)) (M.n (b.label j)) = Real.cosh (L ((edgeMap P).read t i j)) :=
    by rw [b.product,hb]; exact edge_gramOf _ _ _ _ ne
  refine ⟨(Sharp.nearest_foot M.hn b ne).1,?_,he⟩
  apply Real.cosh_strictMonoOn.injOn (hyp_distance _ _).1 (g.1 _).le
  rw [(hyp_distance _ _).2,Sharp.foot_pair,lorentz_swap,he]

include conn o sev in
theorem cover_length :
    ∃ L, Geometry P L ∧ (∀ K, Equations P K → K = L) ∧
      ∀ t, (∃ h, M.Lift t h) ∧ ∀ h, M.Lift t h →
        ∃ b : Tile M.n, M.Readings L t b ∧
          ∀ z i, (h z).val ∈ plane (M.n (b.label i)) ↔ row standard z.val i = 0 := by
  letI := M.metric
  obtain ⟨L,g,hL,s,d,_,_,_,_,all⟩ := turn_marking P conn o sev
  obtain ⟨F,_,_,tiles⟩ := all M
  refine ⟨L,g,hL,fun t => ?_⟩
  let A := gramOf (edgeMap P) _ s.pos t
  let e := blockHomeomorph A standard
  obtain ⟨⟨k,ck,hk⟩,straight⟩ := tiles t
  have eq (z) : M.π (k z) = M.homeo (point (standard_compatible P) t (e z)) := hk z
  constructor
  · exact ⟨k ∘ e.symm,ck.comp e.symm.continuous,fun z =>
      (eq _).trans (by rw [e.apply_symm_apply])⟩
  intro h hh
  obtain ⟨b,hb,hc,_⟩ := straight (h ∘ e) (hh.1.comp e.continuous) (fun z => hh.2 (e z))
  refine ⟨b,M.readings g (s := s) t b hb,?_⟩
  intro z i
  obtain ⟨x,rfl⟩ := e.surjective z
  exact (hc x i).trans (change_cut_iff standard x.property).symm

end CFMPA.Descent.Marking.MetricTarget
