import Lean_Code.Foundations.Descent.IdealAction

/-! R1 §7. A boundary-only criterion for exact marked deck rigidity.
No extension of a given boundary map to the complement of the ideal set
and no coarse tracking of interior points are needed in this step. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

variable {I J Z : Type} {d : H → H → ℝ} {n m : I → V4}

private theorem distance_self (hd : Distance d) (x : H) : d x x = 0 := by
  obtain ⟨hp,he⟩ := hd x x
  rw [x.property.1,neg_neg] at he
  refine le_antisymm (le_of_not_gt fun h => ?_) hp
  have hh := (cosh_lt le_rfl hp).mpr h
  rw [Real.cosh_zero,he] at hh
  exact lt_irrefl _ hh

theorem exact_of_cross_ratios (hd : Distance d)
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (m i) (m i) = 1)
    (dev : Z → H) (g : Z → Z)
    (flags : ∀ z, MatchedFlags n m (dev z) (dev (g z)))
    {p q : J → Space} (hp : ∀ i, ∑ j, (p i j)^2 = 1) (hq : ∀ i, ∑ j, (q i j)^2 = 1)
    (ip : Function.Injective p) (iq : Function.Injective q)
    (sp : Submodule.span ℝ (Set.range (light ∘ p)) = ⊤)
    (sq : Submodule.span ℝ (Set.range (light ∘ q)) = ⊤)
    (cp : ∀ i, CircleSpan p (n i)) (cq : ∀ i, CircleSpan q (m i))
    (mark : ∀ i j, lorentz (light (p j)) (n i) = 0 ↔ lorentz (light (q j)) (m i) = 0)
    (cross : CrossRatios (distortion p q)) {a b c : J}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ G : H ≃ H, (∀ x y, d (G x) (G y) = d x y) ∧
      (∀ i, G '' plane (n i) = plane (m i)) ∧ ∀ z, G (dev z) = dev (g z) := by
  obtain ⟨A,t,hA,ht,he⟩ := ideal_extension hp hq ip iq sp sq cross ab ac bc
  obtain ⟨G,hG⟩ := ambient_of_light A hA (hp a) (hq a) (ht a) (he a)
  have iso := ambient_distance hd A hA G hG
  have matchG (i) := map_circle A ht he (cp i) (cq i) (mark i) G hG
  have approx : Approximation d Set.univ G :=
    ⟨G,iso,Set.image_univ.trans G.surjective.range_eq,0,fun x _ => (distance_self hd _).le⟩
  obtain ⟨F,hF,_,hP,h⟩ := exact_of_approximation hd hn hm
    (fun _ => Set.subset_univ _) matchG approx dev g flags
  exact ⟨F,hF,hP,h⟩

theorem approx_of_exact {f : H → H} (hd : Distance d)
    (dev : Z → H) (g : Z ≃ Z) (conj : ∀ z, f (dev z) = dev (g z))
    (G : H ≃ H) (hg : ∀ x y, d (G x) (G y) = d x y) (agree : ∀ z, G (dev z) = dev (g z)) :
    Approximation d (Set.range dev) f := by
  refine ⟨G,hg,?_,0,?_⟩
  · rw [← Set.range_comp,show G ∘ dev = dev ∘ g from funext agree,
      Function.Surjective.range_comp g.surjective]
  · rintro _ ⟨z,rfl⟩
    rw [conj,agree,distance_self hd]

end
end CFMP7.Descent.Rigidity
