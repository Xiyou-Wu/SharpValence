import Lean_Code.Foundations.Geometry.EdgeDescent

noncomputable section
namespace CFMP7.Frame.Edge.Belt
open Realization Hyperbolic Spec Real Metric
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram} {k : ℕ}
variable {c : Compatible P G} {o : ∀ t, Ordinary (G t)} {t : Fin k → T}
  {τ : Fin k → Equiv.Perm Idx} {x : ∀ i, Body (G (t i)) (o (t i))}
  {i j : Fin k} {R : V4 ≃ₗ[ℝ] V4} {r : ℝ}

variable (b : Belt c o t τ x) (d : Good o t τ x R r)

include b d in
theorem centers (i j : Fin k) : point c (t i) (x i).pt = point c (t j) (x j).pt :=
  b.same_point d (mem_ball_self d.pos) (mem_ball_self d.pos)
    ((d.piece i).center.trans (d.piece j).center.symm)

include b d in
theorem cuts (i j : Fin k) : point c (t i) (x i).pt ∈ boundary c ↔
    x j ∈ trunc (G (t j)) (o (t j)) := by
  rw [b.centers d i j]
  exact point_boundary c _ _

include b in
theorem ball_chart (i : Fin k) :
    ∃ (r : ℝ) (U : Set (Glued c)) (φ : Glued c → V4),
      0 < r ∧ IsOpen U ∧ point c (t i) (x i).pt ∈ U ∧
      φ (point c (t i) (x i).pt) = pole ∧
      Set.BijOn φ U (modelBall (point c (t i) (x i).pt ∈ boundary c) r) ∧
      (∀ z ∈ U, z ∈ boundary c ↔ point c (t i) (x i).pt ∈ boundary c ∧ φ z 3 = 0) ∧
      (∀ s (y : Piece (G s)), point c s y ∈ U →
        ∃ W : Set (Piece (G s)), IsOpen W ∧ y ∈ W ∧
          ∀ w ∈ W, ∀ z ∈ W, -lorentz (φ (point c s w)) (φ (point c s z)) =
            distCosh (G s) w.val z.val) ∧
      ∀ s : ℝ, 0 < s → s < r → ∃ K : Set (Glued c), IsCompact K ∧ K ⊆ U ∧
        ∀ z ∈ U, φ z 0 ≤ cosh s → z ∈ K := by
  obtain ⟨R,r,d⟩ := b.good i
  obtain ⟨φ,hφ⟩ := b.read d
  refine ⟨r,domain c t x r,φ,d.pos,b.open_domain d,⟨i,x i,mem_ball_self d.pos,rfl⟩,
    (hφ i _ (mem_ball_self d.pos)).trans (d.piece i).center,⟨?_,?_,?_⟩,?_,
    b.on_pieces d hφ,compact d hφ⟩
  · rintro _ ⟨j,u,hu,rfl⟩
    rw [hφ _ u hu,b.cuts d i j]
    exact ((d.piece j).onto.1 hu).1
  · rintro _ ⟨j,u,hu,rfl⟩ _ ⟨a,v,hv,rfl⟩ he
    rw [hφ _ u hu,hφ _ v hv] at he
    exact b.same_point d hu hv he
  · intro z hz
    obtain ⟨j,hj⟩ := b.turns.cover z
    rw [b.cuts d i j] at hz
    obtain ⟨u,hu,he⟩ := (d.piece j).onto.2.2 (show z ∈ _ from ⟨hz,hj⟩)
    exact ⟨_,⟨j,u,hu,rfl⟩,(hφ _ u hu).trans he⟩
  · rintro _ ⟨j,u,hu,rfl⟩
    rw [hφ _ u hu,b.cuts d i j,point_boundary]
    exact (d.piece j).bd _ hu

end CFMP7.Frame.Edge.Belt
