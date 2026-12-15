import Lean_Code.Foundations.Descent.Planes

/-! R1 §7. From a bounded-distance isometry to the prescribed pointwise
deck transformation. A flag is permitted to use a corner repeatedly. There
is no existence or separation hypothesis on pairs of *unused* planes. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

/-- Two ordered endpoints satisfying the normal-product formula. -/
structure Ends (n m : V4) (x y : H) : Prop where
  separated : lorentz m n < -1
  first : x ∈ plane n
  second : y ∈ plane m
  formula : lorentz x.val y.val = lorentz m n

/-- A point and its marked target use the same flag coefficients. Every
vertex used in every center has the same ordered pair of plane labels. -/
def MatchedFlags {I : Type} (n m : I → V4) (x y : H) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (L : J → Type) (_ : ∀ j, Fintype (L j))
    (v w : ∀ j, L j → V4) (t : J → ℝ),
    x.val = flagPoint v t ∧ y.val = flagPoint w t ∧
    ∀ j k, ∃ (a b : I) (u u' z z' : H), Ends (n a) (n b) u u' ∧
      Ends (m a) (m b) z z' ∧ v j k = u.val ∧ w j k = z.val

variable {d : H → H → ℝ} {K : Set H} {f : H → H}
  {Z I : Type} [MetricSpace Z] {n m : I → V4}

omit [MetricSpace Z] in
theorem exact_of_approximation (hd : Distance d)
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (m i) (m i) = 1)
    (inside : ∀ i, plane (n i) ⊆ K) (planes : ∀ i, f '' plane (n i) = plane (m i))
    (approx : Approximation d K f) (dev : Z → H) (g : Z → Z)
    (flags : ∀ z, MatchedFlags n m (dev z) (dev (g z))) :
    ∃ G : H ≃ H, (∀ x y, d (G x) (G y) = d x y) ∧ G '' K = K ∧
      (∀ i, G '' plane (n i) = plane (m i)) ∧ ∀ z, G (dev z) = dev (g z) := by
  obtain ⟨G, hg, GK, B, hb⟩ :=
    named_planes (fun i => plane (n i)) (fun i => plane (m i)) inside planes approx
  have hp (i) := plane_matching hd G hg (hn i) (hm i) (hb i).1 (hb i).2
  obtain ⟨A, hA, hlin⟩ := linear_extension hd G hg
  refine ⟨G, hg, GK, hp, pointwise_of_flags dev g G A (fun x => hA x x) hlin ?_⟩
  intro z
  obtain ⟨J, hJ, L, hL, v, w, t, hv, hw, corners⟩ := flags z
  refine ⟨J, hJ, L, hL, v, w, t, hv, hw, ?_⟩
  intro j k
  obtain ⟨a,b,u,u',q,q',p1,p2,ev,ew⟩ := corners j k
  have foot := (unique_foot hd (hn a) (hn b) p1.separated p1.first p1.second p1.formula).1
  have uniq := (unique_foot hd (hm a) (hm b) p2.separated p2.first p2.second p2.formula).2
  have eq : G u = q := by
    apply uniq _ (G u')
    rw [← hp a, ← hp b]
    refine ⟨⟨u, p1.first, rfl⟩, ⟨u', p1.second, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    rw [hg, hg]
    exact foot.2.2 _ hr _ hs
  rw [ev, ew, ← hlin, eq]

/-- The outstanding analytic theorem BKM remains an explicit argument.
Only the marked planes and actual matched flag expressions are needed
after applying that theorem. -/
theorem isometry_of_bkm (bkm : BKM) (hd : Distance d) (hk : Domain K)
    (null : NullAtInfinity K) (hq : Quasi d K f)
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (m i) (m i) = 1)
    (inside : ∀ i, plane (n i) ⊆ K) (planes : ∀ i, f '' plane (n i) = plane (m i))
    (dev : Z → H) (isodev : ∀ x y, d (dev x) (dev y) = dist x y) (g : Z → Z)
    (flags : ∀ z, MatchedFlags n m (dev z) (dev (g z))) :
    Isometry g := by
  obtain ⟨G, hG, _, _, he⟩ := exact_of_approximation hd hn hm inside planes
    (bkm d K hd hk null f hq) dev g flags
  exact isometry_of_agreement dev isodev g G hG he

theorem isometry_of_bilipschitz (bkm : BKM) (hd : Distance d) (hk : Domain K)
    (null : NullAtInfinity K) (onto : f '' K = K) {L : ℝ} (hL : 1 ≤ L)
    (bounds : ∀ x ∈ K, ∀ y ∈ K, d x y ≤ L * d (f x) (f y) ∧ d (f x) (f y) ≤ L * d x y)
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (m i) (m i) = 1)
    (inside : ∀ i, plane (n i) ⊆ K) (planes : ∀ i, f '' plane (n i) = plane (m i))
    (dev : Z → H) (isodev : ∀ x y, d (dev x) (dev y) = dist x y) (g : Z → Z)
    (flags : ∀ z, MatchedFlags n m (dev z) (dev (g z))) :
    Isometry g := by
  have self (x : H) (_ : x ∈ K) : d x x = 0 := by
    obtain ⟨hp,he⟩ := hd x x
    rw [x.property.1, neg_neg] at he
    refine le_antisymm (le_of_not_gt fun h => ?_) hp
    have hlt := (cosh_lt le_rfl hp).mpr h
    rw [Real.cosh_zero, he] at hlt
    exact (lt_irrefl _ hlt)
  exact isometry_of_bkm bkm hd hk null (quasi_of_bilipschitz self onto hL bounds)
    hn hm inside planes dev isodev g flags

/-- It suffices to compare lengths before developing. The restriction
of f to K is the conjugate of the original deck transformation. -/
theorem isometry_of_deck (bkm : BKM) (hd : Distance d) (hk : Domain K)
    (null : NullAtInfinity K) (dev : Z → H) (image : Set.range dev = K)
    (isodev : ∀ x y, d (dev x) (dev y) = dist x y)
    (g : Z ≃ₜ Z) (conj : ∀ z, f (dev z) = dev (g z))
    {L : ℝ} (hL : 1 ≤ L)
    (bounds : ∀ x y, dist x y ≤ L * dist (g x) (g y) ∧ dist (g x) (g y) ≤ L * dist x y)
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (m i) (m i) = 1)
    (inside : ∀ i, plane (n i) ⊆ K) (planes : ∀ i, f '' plane (n i) = plane (m i))
    (flags : ∀ z, MatchedFlags n m (dev z) (dev (g z))) :
    Isometry g := by
  subst K
  have onto : f '' Set.range dev = Set.range dev := by
    rw [← Set.range_comp, show f ∘ dev = dev ∘ g from funext conj,
      Function.Surjective.range_comp g.surjective]
  refine isometry_of_bilipschitz bkm hd hk null onto hL ?_ hn hm inside planes
    dev isodev g flags
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [conj, conj, isodev, isodev]
  exact bounds x y

end
end CFMP7.Descent.Rigidity

