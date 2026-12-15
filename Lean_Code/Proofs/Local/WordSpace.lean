import Lean_Code.Proofs.Local.ReadSeams
import Lean_Code.Proofs.Family.Projection
import Lean_Code.Proofs.Family.Gap
import Lean_Code.Proofs.Descent.Radial
import Lean_Code.Proofs.Descent.Connected

/-! R2 §12. Actual intrinsic metrics on word spaces and the action of
a cyclic shift on their underlying topological gluings. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Descent CFMPA.Family
variable {n : ℕ} [NeZero n] {w v : Word n}

structure WordSpace (w : Word n) where
  L : Edge (pairing w) → ℝ
  geo : Geometry (pairing w) L
  h : ∀ e, 1 < Real.cosh (L e)
  d : MetricSpace (Glued (gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) h))
  top : metricTopology d = (inferInstance : TopologicalSpace
    (Glued (gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) h)))
  localPieces : LocalPieces (gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) h) d
  intrinsic : letI := d
              Marking.Intrinsic (Glued (gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) h))

namespace WordSpace
variable (M : WordSpace w) (N : WordSpace v)

abbrev A := gramOf (edgeMap (pairing w)) (Real.cosh ∘ M.L) M.h
abbrev c : Compatible (pairing w) M.A := gramOf_compatible _ _ _
def Space := Glued M.c
instance : MetricSpace M.Space := M.d

theorem exists_space (w : Word n) (hn : 2 ≤ n) : Nonempty (WordSpace w) := by
  obtain ⟨L,geo⟩ := Family.realization w hn
  obtain ⟨s,_,atlas⟩ := geo.2
  let c := gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) s.pos
  haveI := PathMetric.preconnected_of_face c (face_connected w)
  obtain ⟨d,ht,hd,_,_,_,hi⟩ := PathMetric.upgrade c atlas
  exact ⟨L,geo,s.pos,d,ht,hd,hi⟩

def identify : M.Space ≃ₜ Glued M.c where
  toEquiv := Equiv.refl _
  continuous_toFun := by
    change @Continuous _ _ (metricTopology M.d) _ id
    rw [M.top]
    exact continuous_id
  continuous_invFun := by
    change @Continuous _ _ _ (metricTopology M.d) id
    rw [M.top]
    exact continuous_id

def includePiece (t : Tet n) (u : Piece (M.A t)) : M.Space := point M.c t u

theorem include_cont (t : Tet n) : Continuous (M.includePiece t) :=
  M.identify.symm.continuous.comp (show Continuous (point M.c t) from
    continuous_quot_mk.comp continuous_sigmaMk)

theorem include_onto (x : M.Space) : ∃ t u, M.includePiece t u = x := by
  obtain ⟨⟨t,u⟩,h⟩ := Quot.exists_rep (M.identify x)
  exact ⟨t,u,h⟩

theorem include_metric : Marking.PieceMetric M.includePiece := by
  intro t u
  obtain ⟨s,hs,hu,he⟩ := M.localPieces t u
  filter_upwards [hs.mem_nhds hu] with z hz
  exact he _ hu _ hz

theorem extract (hn : 2 ≤ n) (f : M.Space ≃ᵢ N.Space) :
    ∃ F : Family.Iso w v, ∀ t (u : Piece (M.A t)), ∃ y : Piece (N.A (F.f t)),
      y.val = u.val ∧ f (M.includePiece t u) = N.includePiece (F.f t) y := by
  obtain ⟨S⟩ := Family.word_model w hn M.geo M.h M.d M.localPieces
  obtain ⟨T⟩ := Family.word_model v hn N.geo N.h N.d N.localPieces
  let g := (M.identify.symm.trans f.toHomeomorph).trans N.identify
  obtain ⟨F,hF⟩ := isometry_iso S T g (fun x y => f.dist_eq x y)
  refine ⟨F,fun t u => ?_⟩
  obtain ⟨y,hy,he⟩ := hF t u
  rw [(F.image hn t.1 t.2).2] at hy
  exact ⟨y,hy,he⟩

variable (hn : 2 ≤ n) (F : Family.Iso w v)
include hn F

theorem gram (t) : M.A t = N.A (F.f t) := F.gram_eq hn M.geo N.geo M.h N.h t

theorem push_exists :
    ∃ f : M.Space → N.Space, Continuous f ∧ ∀ t (x : Piece (M.A t)),
      ∃ y : Piece (N.A (F.f t)), y.val = x.val ∧ f (M.includePiece t x) = N.includePiece (F.f t) y := by
  let send (t) (x : Piece (M.A t)) : Piece (N.A (F.f t)) :=
    ⟨x.val,by rw [← M.gram N hn F]; exact x.property⟩
  let φ (x : Pieces M.A) := N.includePiece (F.f x.1) (send x.1 x.2)
  have he : ∀ a b, Seam M.c a b → φ a = φ b := by
    intro a b hab
    cases hab with
    | face t i x =>
      have hσ (u) : F.σ u = Equiv.refl _ := (F.image hn u.1 u.2).2
      have mate : F.f ((pairing w).mate t i) = (pairing v).mate (F.f t) i := by
        rw [F.mate,hσ]; rfl
      have lab : (pairing w).label t i = (pairing v).label (F.f t) i := by
        apply Equiv.ext; intro j
        simpa [hσ] using F.label t i j
      let z : Face (N.A (F.f t)) i := ⟨x.val,by rw [← M.gram N hn F]; exact x.property⟩
      apply Eq.trans (glued_pair N.c (F.f t) i z)
      apply congrArg (Quot.mk (Seam N.c))
      apply Sigma.ext mate.symm
      have hh : ∀ {a b : Tet n} (u : Piece (N.A a)) (v : Piece (N.A b)),
          a = b → u.val = v.val → HEq u v := by
        rintro a b u v rfl e; exact heq_of_eq (Subtype.ext e)
      apply hh _ _ mate.symm
      change move ((pairing v).label (F.f t) i) x.val = move ((pairing w).label t i) x.val
      rw [lab]
  have hc : Continuous φ := by
    apply continuous_sigma_iff.mpr
    intro t
    exact (N.include_cont _).comp (show Continuous (send t) from continuous_subtype_val.subtype_mk _)
  exact ⟨(Quot.lift φ he) ∘ M.identify,(continuous_quot_lift he hc).comp M.identify.continuous,
    fun t x => ⟨send t x,rfl,rfl⟩⟩

end WordSpace
end CFMPA.Kojima
