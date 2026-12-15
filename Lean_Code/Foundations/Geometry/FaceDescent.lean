import Lean_Code.Foundations.Geometry.QuotientPatch

noncomputable section
namespace CFMP7.Frame
open Realization Hyperbolic Spec Metric
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}
  {t s : T} {i j : Idx} {h : Ordinary (G t)} {g : Ordinary (G s)}
  {F L : Vec ≃ₗ[ℝ] V4} {r : ℝ} {x : Body (G t) h} {y : Body (G s) g}
  {c : Compatible P G}

theorem Joins.lift (J : Joins c x i y j F L r)
    (hu : ∀ u ∈ ball x r, ∀ k, u.pt.val k = 0 → k = i)
    {u} (hh : u ∈ ball x r) {w : Pieces G}
    (e : Quot.mk (Seam c) (rawPoint G u) = Quot.mk (Seam c) w) :
    rawPoint G u = w ∨ ∃ v ∈ ball y r, rawPoint G v = w ∧ place L v = place F u := by
  have H : regular (rawPoint G u) :=
    fun a b ha hb => (hu _ hh _ ha).trans (hu _ hh _ hb).symm
  refine ((regular_fiber c H).mp e).imp_right fun hw => ?_
  have aux {a b : Pieces G} (h : Seam c a b) : ∃ k, a.2.val k = 0 := by
    cases h with
    | face t i x => exact ⟨i,x.property.2⟩
  obtain ⟨k,hk⟩ := aux hw
  obtain ⟨v,hv,_,hvw,he⟩ := J u hh ((hu u hh k hk) ▸ hk)
  exact ⟨v,hv,seam_unique c H hvw hw,he⟩

theorem coordinate_descent (J : Joins c x i y j F L r) (K : Joins c y j x i L F r)
    (hu : ∀ u ∈ ball x r, ∀ k, u.pt.val k = 0 → k = i)
    (hv : ∀ v ∈ ball y r, ∀ k, v.pt.val k = 0 → k = j)
    (hd : Disjoint (rawPoint G '' ball x r) (rawPoint G '' ball y r)) :
    let U := point c t '' (Body.pt '' ball x r) ∪ point c s '' (Body.pt '' ball y r)
    IsOpen U ∧ ∃ φ : Glued c → V4,
      (∀ u ∈ ball x r, φ (point c t u.pt) = place F u) ∧
      (∀ v ∈ ball y r, φ (point c s v.pt) = place L v) := by
  intro U
  let q := Quot.mk (Seam c)
  let A := rawPoint G '' ball x r
  let B := rawPoint G '' ball y r
  have H : U = q '' (A ∪ B) := by
    simp only [U,A,B,Set.image_union,Set.image_image]
    rfl
  have op : q ⁻¹' U = A ∪ B := by
    rw [H]
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro w ⟨_,(⟨u,hh,rfl⟩|⟨v,hh,rfl⟩),e⟩
    · rcases J.lift hu hh e with rfl|⟨v,hv,rfl,_⟩
      · exact .inl ⟨_,hh,rfl⟩
      · exact .inr ⟨_,hv,rfl⟩
    · rcases K.lift hv hh e with rfl|⟨u,hu,rfl,_⟩
      · exact .inr ⟨_,hh,rfl⟩
      · exact .inl ⟨_,hu,rfl⟩
  refine ⟨?_,?_⟩
  · change IsOpen (q ⁻¹' U)
    rw [op]
    exact (raw_open _ _).union (raw_open _ _)
  classical
  letI : Nonempty (Body (G t) h) := ⟨x⟩
  letI : Nonempty (Body (G s) g) := ⟨y⟩
  let f (z : Pieces G) : V4 := if z ∈ A then place F (Function.invFun (rawPoint G
    (t := t) (h := h)) z) else place L (Function.invFun (rawPoint G (t := s) (h := g)) z)
  have fA (u) (hh : u ∈ ball x r) : f (rawPoint G u) = place F u := by
    unfold f
    rw [if_pos (show rawPoint G u ∈ A from ⟨u,hh,rfl⟩),Function.leftInverse_invFun raw_inj]
  have fB (v) (hh : v ∈ ball y r) : f (rawPoint G v) = place L v := by
    have ne : rawPoint G v ∉ A := fun ha => Set.disjoint_left.mp hd ha ⟨v,hh,rfl⟩
    unfold f
    rw [if_neg ne,Function.leftInverse_invFun raw_inj]
  have hs : Function.Surjective q := by
    intro z; induction z using Quot.inductionOn with | _ a => exact ⟨a,rfl⟩
  let w := Function.surjInv hs
  have hw (z) : q (w z) = z := Function.surjInv_eq hs _
  refine ⟨f ∘ w,fun u hh => ?_,fun v hh => ?_⟩
  · rcases J.lift hu hh (hw (point c t u.pt)).symm with e|⟨v,hv,e,he⟩
    · exact (congrArg f e.symm).trans (fA u hh)
    · exact (congrArg f e.symm).trans ((fB v hv).trans he)
  · rcases K.lift hv hh (hw (point c s v.pt)).symm with e|⟨u,hu,e,he⟩
    · exact (congrArg f e.symm).trans (fB v hh)
    · exact (congrArg f e.symm).trans ((fA u hu).trans he)

end CFMP7.Frame
