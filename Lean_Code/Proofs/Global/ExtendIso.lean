import Lean_Code.Proofs.Global.IsoSpan
import Lean_Code.Foundations.Descent.AmbientProper

/-! R2 §3. Extend a local isometry across the full hyperboloid.
The time orientation is fixed by a single point of the given set. -/
noncomputable section
namespace CFMPA.Development
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

theorem extend_linear (g : H ≃ H) (hg : ∀ x y, hypDist (g x) (g y) = hypDist x y) :
    ∃ G : V4 ≃ₗ[ℝ] V4, (∀ x y, lorentz (G x) (G y) = lorentz x y) ∧
      ∀ x : H, G x.val = (g x).val := by
  have hn : (interior (univ : Set H)).Nonempty := by
    rw [interior_univ]
    exact ⟨⟨![1,0,0,0],by norm_num [lorentz,show (![1,0,0,0] : V4) 2 = 0 from rfl,show (![1,0,0,0] : V4) 3 = 0 from rfl]⟩,mem_univ _⟩
  obtain ⟨G,hG,eG⟩ := extend_subset univ hn g (fun x _ y _ => hg x y)
  exact ⟨G,hG,fun x => eG x (mem_univ _)⟩

private theorem future {z : V4} (u : H) (hz : lorentz z z = -1)
    (hu : lorentz z u.val ≤ 0) : 0 < z 0 := by
  rcases lt_trichotomy (z 0) 0 with h|h|h
  · have hn : lorentz (-z) (-z) = -1 := by simpa [lorentz] using hz
    have H := product_one ⟨-z,hn,neg_pos.mpr h⟩ u
    simp only [lorentz,Pi.neg_apply] at H hu
    linarith
  · unfold lorentz at hz
    rw [h] at hz
    nlinarith [sq_nonneg (z 1),sq_nonneg (z 2),sq_nonneg (z 3)]
  exact h

theorem realize (G : V4 ≃ₗ[ℝ] V4) (hG : ∀ x y, lorentz (G x) (G y) = lorentz x y)
    (x y : H) (e : G x.val = y.val) :
    ∃ g : H ≃ H, (∀ x y, hypDist (g x) (g y) = hypDist x y) ∧
      ∀ x : H, (g x).val = G x.val := by
  have HH (G : V4 ≃ₗ[ℝ] V4) (hG : ∀ x y, lorentz (G x) (G y) = lorentz x y)
      (x y : H) (e : G x.val = y.val) (z : H) :
      lorentz (G z.val) (G z.val) = -1 ∧ 0 < G z.val 0 := by
    have hz := (hG z.val _).trans z.property.1
    exact ⟨hz,future y hz (by rw [← e,hG];linarith [product_one z x])⟩
  have inv (u v) : lorentz (G.symm u) (G.symm v) = lorentz u v := by
    rw [← hG,G.apply_symm_apply,G.apply_symm_apply]
  let g : H ≃ H := {
    toFun := fun z => ⟨_,HH G hG x y e z⟩
    invFun := fun z => ⟨_,HH G.symm inv y x (by rw [← e,G.symm_apply_apply]) z⟩
    left_inv := fun z => Subtype.ext (G.symm_apply_apply _)
    right_inv := fun z => Subtype.ext (G.apply_symm_apply _) }
  refine ⟨g,fun u v => ?_,fun _ => rfl⟩
  change CFMP7.Hyperbolic.invCosh (-lorentz (G u.val) (G v.val)) = _
  rw [hG];rfl

theorem unique_iso (S : Set H) (hi : (interior S).Nonempty) (g f : H ≃ H)
    (hg : ∀ x y, hypDist (g x) (g y) = hypDist x y)
    (hf : ∀ x y, hypDist (f x) (f y) = hypDist x y)
    (h : EqOn g f S) : g = f := by
  obtain ⟨G,hG,eG⟩ := extend_linear g hg
  obtain ⟨F,hF,eF⟩ := extend_linear f hf
  have eq : G.toLinearMap = F.toLinearMap := by
    apply LinearMap.ext_on (span_inside hi)
    rintro _ ⟨x,rfl⟩
    exact (eG _).trans ((congrArg Subtype.val (h x.property)).trans (eF _).symm)
  exact Equiv.ext fun x => Subtype.ext
    ((eG x).symm.trans ((LinearMap.congr_fun eq x.val).trans (eF x)))

theorem extend_iso (S : Set H) (hi : (interior S).Nonempty) (φ : H → H)
    (h : ∀ x ∈ S, ∀ y ∈ S, hypDist (φ x) (φ y) = hypDist x y) :
    ∃! g : H ≃ H, (∀ x y, hypDist (g x) (g y) = hypDist x y) ∧ EqOn g φ S := by
  obtain ⟨G,hG,eG⟩ := extend_subset S hi φ h
  obtain ⟨x,hx⟩ := id hi
  obtain ⟨g,hg,eg⟩ := realize G hG x (φ x) (eG x (interior_subset hx))
  have hs : EqOn g φ S := fun y hy => Subtype.ext ((eg y).trans (eG y hy))
  exact ⟨g,⟨hg,hs⟩,fun f hf => unique_iso S hi f g hf.1 hg (hf.2.trans hs.symm)⟩

end CFMPA.Development
