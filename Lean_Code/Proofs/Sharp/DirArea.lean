import Lean_Code.Proofs.Sharp.QuotStar
import Lean_Code.Proofs.Descent.DirDarts
import Lean_Code.Proofs.Family.Cone

/-! R2 Lemma 7.2. The target triangulation and Gauss–Bonnet from a
Dirichlet domain of the upper-half-plane covering. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane CFMPA.Sharp Real Set MeasureTheory
open scoped Classical
variable {Γ Y : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace Y] [T2Space Y]
    (h : Action Γ) (o : H) (p : XY → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (hs : ∀ y, ∃ z : H, p z.val = y)
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w)

def cornerMap (a : Tiles Γ o) (j : Sharp.Dart (Edge Γ o)) : QuotVertex Γ o p :=
  ⟨p ((a.t j.1).vertex j.2).val,_,a.corner j.1 j.2,rfl⟩

include h hp hs group in
theorem dirichlet_angles [Fintype (Edge Γ o)] (a : Tiles Γ o) (y : QuotVertex Γ o p) :
    atVertex (cornerMap o p a) (fun j => (a.t j.1).angle j.2) y = 2*π := by
  have H := vertices_sum h p hp group a.t (fun z => projected_cover h p group a z (hs z))
    (projected_sep h p group a) y.val (projected_vertex h p group a y.val y.property)
  rw [atVertex,Finset.sum_filter,Fintype.sum_prod_type]
  simpa only [Subtype.ext_iff,cornerMap] using H

include h hp hs group in
theorem dirichlet_target [Fintype (Edge Γ o)] [Fintype (QuotVertex Γ o p)] :
    ∃ (u : Edge Γ o → Triangle) (w : Sharp.Dart (Edge Γ o) → QuotVertex Γ o p)
      (l : Y → Edge Γ o),
      (2*euler Γ o p = 2*(Fintype.card (QuotVertex Γ o p) : ℤ) - Fintype.card (Edge Γ o)) ∧
      (∀ y, atVertex w (fun j => (u j.1).angle j.2) y = 2*π) ∧
      FaceCharts p u id l (fun _ => p) := by
  obtain ⟨a⟩ := make_tiles h o
  obtain ⟨l,hc⟩ := projected_charts h p group a hs
  exact ⟨a.t,cornerMap o p a,l,by simpa only [Nat.card_eq_fintype_card] using h.twice o p,
    dirichlet_angles h o p hp hs group a,hc⟩

include h hp hs group in
theorem dirichlet_area [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : LocalProjection μ p {z | 0 < z.2}) :
    μ.real univ = -2 * π * euler Γ o p := by
  letI : Finite (Edge Γ o) := finite_edges h o
  letI := Fintype.ofFinite (Edge Γ o)
  letI := h.quot_finite o p
  letI := Fintype.ofFinite (QuotVertex Γ o p)
  obtain ⟨u,w,l,hχ,ht,hc⟩ := dirichlet_target h o p hp hs group
  have H (g) : LocalProjection μ p (u g).points := fun _ hz => hm _ ((u g).positive hz)
  exact gauss_bonnet μ p u w _ hχ ht H (target_single μ p hc H)

include h hp hs group in
theorem euler_independent [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : LocalProjection μ p {z | 0 < z.2}) (q : H) :
    euler Γ o p = euler Γ q p := by
  have H := (dirichlet_area h o p hp hs group μ hm).symm.trans
    (dirichlet_area h q p hp hs group μ hm)
  exact_mod_cast mul_left_cancel₀ (show -2 * π ≠ 0 by positivity) H

end CFMPA.Dir
