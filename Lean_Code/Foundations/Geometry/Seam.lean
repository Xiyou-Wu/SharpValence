import Lean_Code.Foundations.Geometry.FaceFrame

noncomputable section
namespace CFMP7.Frame
open Realization Hyperbolic Spec
variable {A B : Realization.Gram} {i : Idx} {σ : Equiv.Perm Idx}
  {F G : Vec ≃ₗ[ℝ] V4}

theorem continuation (h : Ordinary A) (g : Ordinary B) (m : Matches A B i σ)
    (hF : ∀ u v, lorentz (F u) (F v) = form A u v) :
    ∃ G : Vec ≃ₗ[ℝ] V4, (∀ u v, lorentz (G u) (G v) = form B u v) ∧
      (∀ x : Vec, x i = 0 → G (move σ x) = F x) ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ z, a * F.symm z i = -b * G.symm z (σ i) := by
  let τ : Equiv.Perm Idx := Equiv.swap 3 i
  have ht : τ 3 = i := Equiv.swap_apply_left _ _
  let U := orderedFrame h τ
  let V := orderedFrame g (τ.trans σ)
  let R := U.symm.trans F
  let L := (V.trans flip).trans R
  have H (x y) : lorentz (R x) (R y) = lorentz x y := by
    change lorentz (F (U.symm x)) (F (U.symm y)) = _
    rw [hF,← ordered_form h τ]
    simp [U]
  refine ⟨L,?_,?_,?_⟩
  · intro x y
    exact (H (flip (V x)) (flip (V y))).trans
      ((mirror_inner south _ _).trans (ordered_form g _ x y))
  · intro x hx
    change F (U.symm (flip (orderedFrame g _ (move σ x)))) = _
    rw [ordered_match h g m τ ht hx]
    exact congrArg F (U.symm_apply_apply _)
  · obtain ⟨a,ha,hu⟩ := ordered_side h τ
    obtain ⟨b,hb,hv⟩ := ordered_side g (τ.trans σ)
    refine ⟨a,b,ha,hb,?_⟩
    intro z
    have eq : U (F.symm z) = flip (V (L.symm z)) := by
      apply R.injective
      change F (U.symm (U _)) = L (L.symm z)
      simp
    have hz := congrFun eq 3
    rw [flip_apply] at hz
    change orderedFrame h τ _ 3 = -orderedFrame g (τ.trans σ) _ 3 at hz
    rw [hu,hv,Equiv.trans_apply,ht,← neg_mul] at hz
    exact hz

theorem normalized_match (m : Matches A B i σ)
    (ht : ∀ x : Vec, x i = 0 → G (move σ x) = F x) (x : Vec) (hx : x i = 0) :
    G (normalize B (move σ x)) = F (normalize A x) := by
  unfold Realization.normalize
  rw [m.form_move hx hx]
  exact ht (scale _ x) (by simp [scale,hx])

theorem row_frame (hF : ∀ u v, lorentz (F u) (F v) = form A u v) (j : Idx) (u : Vec) :
    lorentz (F (Pi.single j 1)) (F u) = row A u j := by
  rw [hF]
  simp [form,Pi.single_apply,ite_mul]


theorem transported_cut (m : Matches A B i σ)
    (hF : ∀ u v, lorentz (F u) (F v) = form A u v)
    (hG : ∀ u v, lorentz (G u) (G v) = form B u v)
    (ht : ∀ x : Vec, x i = 0 → G (move σ x) = F x)
    {x : Vec} (hb : Block A x) (hx : x i = 0)
    (hc : ∀ k, row A x k = 0 → ∀ u, F u 3 = -row A u k) :
    ∀ j, row B (move σ x) j = 0 → ∀ u, G u 3 = -row B u j := by
  intro j hj u
  obtain ⟨k,rfl⟩ := σ.surjective j
  have hk : k ≠ i := by
    intro he
    subst k
    have H := (m.maps_face hb hx).1.strictRow (σ i)
    rw [move_at,hx,hj] at H
    norm_num at H
  rw [m.row_move hx hk] at hj
  have ee : move σ (Pi.single k 1 : Vec) = Pi.single (σ k) 1 := by
    funext l
    obtain ⟨a,rfl⟩ := σ.surjective l
    simp [Pi.single_apply]
  have h := ht (Pi.single k 1) (by simp [hk.symm])
  rw [ee] at h
  have e := hc k hj (F.symm (G u))
  rw [← row_frame hF,F.apply_symm_apply,← h,row_frame hG] at e
  exact e

end CFMP7.Frame
