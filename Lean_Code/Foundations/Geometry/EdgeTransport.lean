import Lean_Code.Foundations.Geometry.EdgeBelt

noncomputable section
namespace CFMP7.Frame.Edge.Belt
open Realization Hyperbolic Spec Real Metric
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram} {k : ℕ}
variable {c : Compatible P G} {o : ∀ t, Ordinary (G t)} {t : Fin k → T}
  {τ : Fin k → Equiv.Perm Idx} {x : ∀ i, Body (G (t i)) (o (t i))}
  {i j : Fin k} {R : V4 ≃ₗ[ℝ] V4} {r : ℝ}

theorem raw_ext {a b : Pieces G} (h : a.1 = b.1) (e : a.2.val = b.2.val) : a = b := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  change s = t at h
  subst t
  exact congrArg (@Sigma.mk T (fun j => Piece (G j)) s) (Subtype.ext e)

theorem seam_characterization {a b : Pieces G} :
    Seam c a b ↔ ∃ l, a.2.val l = 0 ∧ P.mate a.1 l = b.1 ∧
      b.2.val = move (P.label a.1 l) a.2.val := by
  constructor
  · intro h
    cases h with | face t l x => exact ⟨l,x.property.2,rfl,rfl⟩
  · obtain ⟨s,u⟩ := a
    rintro ⟨l,hl,e,h⟩
    let y : Face (G s) l := ⟨u.val,u.property,hl⟩
    have eq : b = sidePoint (G := G) (P.mate s l) (P.label s l l) ((c s l).faceEquiv y) :=
      raw_ext e.symm h
    rw [eq]
    exact .face s l y

theorem bridge {l : Idx} (mate : P.mate (t i) l = t j)
    (across : (x j).pt.val = move (P.label (t i) l) (x i).pt.val)
    (agree : ∀ u : Vec, u l = 0 →
      localMap o t τ R j (move (P.label (t i) l) u) = localMap o t τ R i u)
    (hi : (x i).pt.val l = 0)
    {u} (hu : u ∈ ball (x i) r) (hz : u.pt.val l = 0) :
    ∃ v ∈ ball (x j) r, Seam c (rawPoint G u) (rawPoint G v) ∧
      place (localMap o t τ R j) v = place (localMap o t τ R i) u ∧
      v.pt.val = move (P.label (t i) l) u.pt.val := by
  have m : Matches (G (t i)) (G (t j)) l (P.label (t i) l) := by
    rw [← mate]
    exact c _ _
  let f := sideIsometry (o (t i)) (o (t j)) m
  let X : Side _ (o (t i)) l := ⟨x i,hi⟩
  let U : Side _ (o (t i)) l := ⟨u,hz⟩
  have hX : (f X).val = x j := (identify _ _).symm.injective (Subtype.ext across.symm)
  refine ⟨(f U).val,?_,seam_characterization.mpr ⟨l,hz,mate,rfl⟩,
    normalized_match m agree _ hz,rfl⟩
  rw [← hX,mem_ball]
  change dist (f U) (f X) < r
  rw [f.dist_eq]
  exact hu

variable (b : Belt c o t τ x)

include b in
theorem forward (e : Follows i j) {u} (hu : u ∈ ball (x i) r) (hz : u.pt.val (τ i 2) = 0) :
    ∃ v ∈ ball (x j) r, Seam c (rawPoint G u) (rawPoint G v) ∧
      place (localMap o t τ R j) v = place (localMap o t τ R i) u ∧
      v.pt.val = move (P.label (t i) (τ i 2)) u.pt.val :=
  bridge (b.mate _ _ e) (b.across _ _ e) (b.agree e) (b.axial i).1 hu hz

include b in
theorem prev_mate (e : Follows i j) : P.mate (t j) (τ j 3) = t i := by
  rw [b.three _ _ e,← b.mate _ _ e,P.reverse]

include b in
theorem backward (e : Follows i j) {u} (hu : u ∈ ball (x j) r) (hz : u.pt.val (τ j 3) = 0) :
    ∃ v ∈ ball (x i) r, Seam c (rawPoint G u) (rawPoint G v) ∧
      place (localMap o t τ R i) v = place (localMap o t τ R j) u ∧
      v.pt.val = move (P.label (t j) (τ j 3)) u.pt.val := by
  have inv : P.label (t j) (τ j 3) = (P.label (t i) (τ i 2)).symm := by
    rw [b.three _ _ e,← b.mate _ _ e,P.invLabel]
  refine bridge (b.prev_mate e) ?_ ?_ (b.axial j).2 hu hz
  · rw [inv,b.across _ _ e]
    funext l
    simp [move]
  · intro v hv
    rw [inv]
    have h : move (P.label (t i) (τ i 2)).symm v (τ i 2) = 0 := by
      rw [b.three _ _ e] at hv
      simpa [move] using hv
    rw [← b.agree (R := R) e _ h]
    congr 1
    funext l
    simp [move]

include b in
theorem fiber_step (X : Slice (x i) (τ i) (start (angles G t τ) i) R r)
    {u} (hu : u ∈ ball (x i) r) {w} (hs : Seam c (rawPoint G u) w) :
    ∃ j, ∃ v ∈ ball (x j) r, rawPoint G v = w ∧
      place (localMap o t τ R j) v = place (localMap o t τ R i) u := by
  obtain ⟨l,hl,h,e⟩ := seam_characterization.mp hs
  rcases X.faces u hu l hl with rfl|rfl
  · obtain ⟨j,hj⟩ := Follows.has_next i
    obtain ⟨v,hv,_,he,hv'⟩ := b.forward (R := R) hj hu hl
    exact ⟨j,v,hv,raw_ext ((b.mate _ _ hj).symm.trans h) (hv'.trans e.symm),he⟩
  · obtain ⟨j,hj⟩ := Follows.has_prev i
    obtain ⟨v,hv,_,he,hv'⟩ := b.backward (R := R) hj hu hl
    exact ⟨j,v,hv,raw_ext ((b.prev_mate hj).symm.trans h) (hv'.trans e.symm),he⟩

end CFMP7.Frame.Edge.Belt
