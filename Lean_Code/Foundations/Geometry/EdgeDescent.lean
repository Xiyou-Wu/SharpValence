import Lean_Code.Foundations.Geometry.EdgeInjective

noncomputable section
namespace CFMP7.Frame.Edge.Belt
open Realization Hyperbolic Spec Real Metric
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram} {k : ℕ}
variable {c : Compatible P G} {o : ∀ t, Ordinary (G t)} {t : Fin k → T}
  {τ : Fin k → Equiv.Perm Idx} {x : ∀ i, Body (G (t i)) (o (t i))}
  {i j : Fin k} {R : V4 ≃ₗ[ℝ] V4} {r : ℝ}

def domain (c : Compatible P G) (t : Fin k → T)
    (x : ∀ i, Body (G (t i)) (o (t i))) (r : ℝ) : Set (Glued c) :=
  {z | ∃ i, ∃ u ∈ ball (x i) r, point c (t i) u.pt = z}

def Readable (c : Compatible P G) (t : Fin k → T) (τ : Fin k → Equiv.Perm Idx)
    (x : ∀ i, Body (G (t i)) (o (t i))) (R : V4 ≃ₗ[ℝ] V4) (r : ℝ) (φ : Glued c → V4) :=
  ∀ i, ∀ u ∈ ball (x i) r, φ (point c (t i) u.pt) = place (localMap o t τ R i) u

variable (b : Belt c o t τ x) (d : Good o t τ x R r)

include b d in
theorem lift {u} (hu : u ∈ ball (x i) r) {w : Pieces G}
    (e : point c (t i) u.pt = Quot.mk (Seam c) w) :
    ∃ j, ∃ v ∈ ball (x j) r, rawPoint G v = w ∧
      place (localMap o t τ R j) v = place (localMap o t τ R i) u := by
  let Q : Pieces G → Prop := fun w => ∃ j, ∃ v ∈ ball (x j) r, rawPoint G v = w ∧
      place (localMap o t τ R j) v = place (localMap o t τ R i) u
  refine seam_property c Q ?_ (u := rawPoint G u) e ⟨i,u,hu,rfl,rfl⟩
  rintro a w hs ⟨j,v,hv,rfl,he⟩
  obtain ⟨l,y,hy,hyw,hyv⟩ := b.fiber_step (d.piece j) hv hs
  exact ⟨l,y,hy,hyw,hyv.trans he⟩

include b d in
theorem open_domain : IsOpen (domain c t x r) := by
  let q := Quot.mk (Seam c)
  have he : q ⁻¹' domain c t x r = ⋃ i, rawPoint G '' ball (x i) r := by
    ext w
    constructor
    · rintro ⟨i,u,hu,e⟩
      obtain ⟨j,v,hv,hvw,_⟩ := b.lift d hu e
      exact Set.mem_iUnion.mpr ⟨j,v,hv,hvw⟩
    · intro hw
      obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hw
      exact ⟨i,u,hu,rfl⟩
  change IsOpen (q ⁻¹' domain c t x r)
  rw [he]
  exact isOpen_iUnion fun _ => raw_open _ _

include b d in
theorem read : ∃ φ, Readable c t τ x R r φ := by
  classical
  have H (z : Glued c) : ∃ w : V4, ∀ i, ∀ u ∈ ball (x i) r, point c (t i) u.pt = z →
      w = place (localMap o t τ R i) u := by
    by_cases hz : z ∈ domain c t x r
    · obtain ⟨j,v,hv,rfl⟩ := hz
      refine ⟨place (localMap o t τ R j) v,?_⟩
      intro i u hu e
      obtain ⟨a,y,hy,he,he'⟩ := b.lift d hv (w := rawPoint G u) e.symm
      have ha : a = i := by
        by_contra hn
        exact Set.disjoint_left.mp (d.disjoint a i hn) ⟨y,hy,he⟩ ⟨u,hu,rfl⟩
      subst a
      have h := raw_inj he
      subst y
      exact he'.symm
    · exact ⟨pole,fun i u hu e => (hz ⟨i,u,hu,e⟩).elim⟩
  choose φ hφ using H
  exact ⟨φ,fun i u hu => hφ _ i u hu rfl⟩

variable {φ : Glued c → V4} (hφ : Readable c t τ x R r φ)

include b d hφ in
theorem on_pieces (s : T) (y : Piece (G s)) (hy : point c s y ∈ domain c t x r) :
    ∃ W : Set (Piece (G s)), IsOpen W ∧ y ∈ W ∧
      ∀ w ∈ W, ∀ z ∈ W, -lorentz (φ (point c s w)) (φ (point c s z)) =
        distCosh (G s) w.val z.val := by
  obtain ⟨i,u,hu,e⟩ := hy
  obtain ⟨j,v,hv,hv',_⟩ := b.lift d hu (w := ⟨s,y⟩) e
  let m := @Sigma.mk T (fun t => Piece (G t)) s
  refine ⟨m ⁻¹' (rawPoint G '' ball (x j) r),(raw_open _ _).preimage continuous_sigmaMk,
    ⟨v,hv,hv'⟩,?_⟩
  rintro w ⟨w',hw',he⟩ z ⟨z',hz',hf⟩
  have ht : t j = s := congrArg Sigma.fst he
  have hw : w'.pt.val = w.val := congrArg (fun p : Pieces G => p.2.val) he
  have hz : z'.pt.val = z.val := congrArg (fun p : Pieces G => p.2.val) hf
  have h1 : point c (t j) w'.pt = point c s w := congrArg (Quot.mk (Seam c)) he
  have h2 : point c (t j) z'.pt = point c s z := congrArg (Quot.mk (Seam c)) hf
  rw [← h1,← h2,hφ _ w' hw',hφ _ z' hz']
  change -lorentz (localMap o t τ R j _) (localMap o t τ R j _) = _
  unfold localMap
  rw [chart_form _ _ _ d.axial,hw,hz,ht]
  rfl

include d hφ in
theorem compact (s : ℝ) (hs : 0 < s) (hsr : s < r) :
    ∃ K : Set (Glued c), IsCompact K ∧ K ⊆ domain c t x r ∧
      ∀ z ∈ domain c t x r, φ z 0 ≤ cosh s → z ∈ K := by
  let f (i : Fin k) (v : Body (G (t i)) (o (t i))) := point c (t i) v.pt
  have hf (i : Fin k) : Continuous (f i) := by
    have H : Continuous (rawPoint G (t := t i) (h := o (t i))) :=
      continuous_sigmaMk.comp (chartHomeomorph _ _).symm.continuous
    exact continuous_quot_mk.comp H
  refine ⟨⋃ i, f i '' closedBall (x i) s,isCompact_iUnion fun i =>
    (isClosed_closedBall.isCompact.image (hf i)),?_,?_⟩
  · intro z hz
    obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨i,u,closedBall_subset_ball hsr hu,rfl⟩
  · rintro z ⟨i,u,hu,rfl⟩ hh
    refine Set.mem_iUnion.mpr ⟨i,u,?_,rfl⟩
    have H : cosh (dist u (x i)) = φ (point c (t i) u.pt) 0 := by
      rw [hφ _ u hu,(d.piece i).distance,(d.piece i).center]
      simp [lorentz,pole,localMap]
    exact le_of_not_gt fun h => hh.not_gt (H ▸ (Descent.cosh_lt hs.le dist_nonneg).mpr h)

end CFMP7.Frame.Edge.Belt
