import Lean_Code.Proofs.Descent.ChamberTile

/-! R2 §7. Descend the marked straightening. Radial distance comparison
and intrinsic metrics give an isometry of the compact quotients. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima

variable {W U : Type} {n : W → V4} {m : U → V4}

private theorem global_distance {X Y : Type} [tx : TopologicalSpace X] [MetricSpace Y]
    {p : wallRegion n → X} {q : wallRegion m → Y}
    (d : MetricSpace X) (ht : metricTopology d = tx)
    (S : Chamber n p (@dist _ d.toDist)) (T : Chamber m q dist)
    (dx : @Intrinsic X d) (dy : Intrinsic Y)
    (F : X ≃ₜ Y) (r : wallRegion n ≃ₜ wallRegion m)
    (pf : ∀ a, q (r a) = F (p a))
    (h : ∀ a b, lorentz (vec (r a)) (vec (r b)) = lorentz (vec a) (vec b)) :
    ∀ x y, dist (F x) (F y) = @dist _ d.toDist x y := by
  subst tx
  letI : MetricSpace X := d
  have rad : Radial F := by
    intro z
    obtain ⟨a,rfl⟩ := S.onto z
    rw [← S.cover.isOpenMap.map_nhds_eq (S.cover.continuous.continuousAt (x := a)),Filter.eventually_map]
    filter_upwards [S.radial a,(r.continuous.tendsto a).eventually (T.radial (r a))] with b hb hb'
    rw [pf,pf,h] at hb'
    apply Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    exact hb'.trans hb.symm
  exact (radial_isometry F rad dx dy).dist_eq

variable {V Y : Type} {P : Pairing V} {A : V → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}
  [MetricSpace Y] {q : wallRegion m → Y} (f : Glued c ≃ₜ Y) (T : Chamber m q dist)

private theorem projected_tile (M : Family.Weak.Model c d)
    (g r : wallRegion M.n ≃ₜ wallRegion m) {l : M.I ≃ U} {L : V4 ≃ₗ[ℝ] V4}
    (h : LinearLift g l L) (hr : ∀ x, L (vec x) = vec (r x))
    (F : Glued c ≃ₜ Y) (pg : ∀ x, q (g x) = f (M.π x)) (pr : ∀ x, q (r x) = F (M.π x))
    (H : Chamber M.n M.π (@dist _ d.toDist)) (b : Tile m) (t : V) :
    StraightImages T.hn q (A t) (f ∘ point c t) (F ∘ point c t) := by
  obtain ⟨a,he,_,hm⟩ := tile_of M t
  have k := H.tile T g r h hr a b
  have step (B : Realization.Gram) (u v : Piece B → Y)
      (eq : B = A t) (hw : ∀ (x : Piece B) (y : Piece (A t)), x.val = y.val →
        u x = f (point c t y) ∧ v x = F (point c t y)) (hk : StraightImages T.hn q B u v) :
      StraightImages T.hn q (A t) (f ∘ point c t) (F ∘ point c t) := by
    subst B
    rwa [show f ∘ point c t = u from funext (fun x => (hw x x rfl).1.symm),
      show F ∘ point c t = v from funext (fun x => (hw x x rfl).2.symm)]
  exact step a.A (q ∘ g ∘ blockLift H.hn a) (q ∘ r ∘ blockLift H.hn a) he (fun x y e => by
    change q (g _) = _ ∧ q (r _) = _
    rw [pg,pr,hm x y e]; exact ⟨rfl,rfl⟩) k

def Conclusion (d : MetricSpace (Glued c)) (B : Set Y) : Prop :=
  ∃ F : Glued c ≃ₜ Y,
    (∀ x y, dist (F x) (F y) = @dist _ d.toDist x y) ∧
    Nonempty ((⟨f,f.continuous⟩ : C(Glued c,Y)).HomotopyWith ⟨F,F.continuous⟩
      (fun a => MapsTo a (boundary c) B)) ∧
    ∀ t, StraightImages T.hn q (A t) (f ∘ point c t) (F ∘ point c t)

theorem straighten [Fintype V] [Nonempty V] (M : Family.Weak.Model c d)
    (ht : metricTopology d = (inferInstance : TopologicalSpace (Glued c)))
    (dx : @Intrinsic (Glued c) d) (dy : Intrinsic Y)
    (B : Set Y) (hf : MapsTo f (boundary c) B) : Conclusion f T d B := by
  letI := glued_compact c
  letI := f.compactSpace
  have S := chamberOf M
  obtain ⟨a,_,ha,_⟩ := tile_of M Classical.ofNonempty
  let x := blockLift M.hn a (PathMetric.sample a.A)
  obtain ⟨g,pg⟩ := lift_homeo S.cover T.cover T.onto f x
  obtain ⟨l,L,b,h,hb⟩ := S.recover T f g pg a ha
  obtain ⟨r,hr⟩ := h.realize S.hn T.hn a b
  have qb (i) (y : wallRegion m) (hy : y.val ∈ plane (m i)) : q y ∈ B := by
    obtain ⟨z,rfl⟩ := g.surjective y
    obtain ⟨j,rfl⟩ := l.surjective i
    rw [pg]
    exact hf ((lift_boundary M z).mpr ⟨j,(h.plane_iff j z).mpr hy⟩)
  obtain ⟨F,pF,hom⟩ := S.descend T f g pg r h hr a b ha hb _ B
    (fun z => (lift_boundary M z).mp) qb
  refine ⟨F,global_distance d ht S T dx dy F r pF ?_,hom,
    projected_tile f T M g r h hr F pg pF S b⟩
  intro u v
  rw [← hr,← hr,h.iso]

end CFMPA.Descent.Marking
