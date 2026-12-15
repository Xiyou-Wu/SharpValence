import Lean_Code.Proofs.Family.ConeLift
import Lean_Code.Proofs.Global.ConeSum

/-! R2 Lemma 7.2. Angle sum at every vertex of a single-sheeted
triangulation projected from the hyperbolic plane. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Filter Topology Sector
open scoped Classical

theorem vertices_sum {Y F Γ : Type} [TopologicalSpace Y] [T2Space Y] [Fintype F]
    [Group Γ] [MulAction Γ H] (act : Action Γ) (p : XY → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w)
    (t : F → Triangle) (cov : ∀ y, ∃ g, ∃ z ∈ (t g).points, p z = y)
    (sep : ∀ g h z w, z ∈ interior (t g).points → w ∈ interior (t h).points →
      p z = p w → g = h ∧ z = w)
    (y : Y) (vertex : ∀ g, ∀ z ∈ (t g).points, p z = y → ∃ i, ((t g).vertex i).val = z) :
    ∑ g, ∑ i, (if p ((t g).vertex i).val = y then (t g).angle i else 0) = 2*π := by
  obtain ⟨g,w,hw,hz⟩ := cov y
  let z : H := ⟨w,(t g).positive hw⟩
  have move (j : Tip p t y) : ∃ γ : Γ, γ • base p t y j = z :=
    (group _ _).mp (j.property.trans hz.symm)
  choose γ he using move
  have rays (j : Tip p t y) := transport act (t j.val.1) j.val.2 z (γ j) (he j)
  choose u v hu hv hang hc ho using rays
  let f (j : F × Fin 3) := (t j.1).angle j.2
  let q (j : F × Fin 3) := p ((t j.1).vertex j.2).val = y
  have eq : ∑ j : Tip p t y, f j.val =
      ∑ g, ∑ i, (if p ((t g).vertex i).val = y then (t g).angle i else 0) := by
    rw [← Finset.sum_subtype (Finset.univ.filter q) (by simp : ∀ j, j ∈ Finset.univ.filter q ↔ q j) f,
      Finset.sum_filter,Fintype.sum_prod_type]
  rw [← eq]
  apply cone_sum_pos u v (fun j => f j.val) (fun j => (t _).interior_angle _) hu hv hang
  · intro x _
    obtain ⟨w,k,⟨j,hj⟩,hk,ew⟩ := small_ray z x (lift_cover act p t y hp group cov vertex z hz γ he)
    have h := hc j w hj
    rw [ew] at h
    exact ⟨j,by simpa only [inv_smul_smul₀ hk.ne'] using h.scale_zero (inv_pos.mpr hk)⟩
  intro x i j hi hj
  change cone (0 < ·) (u i) (v i) x at hi
  change cone (0 < ·) (u j) (v j) x at hj
  obtain ⟨w,k,⟨hwi,hwj⟩,hk,ew⟩ := small_ray z x ((ho i).and (ho j))
  rw [ew] at hwi hwj
  exact lift_unique act p t y group sep z γ he w i j (hwi (hi.scale_pos hk)) (hwj (hj.scale_pos hk))

end CFMPA.Dir
