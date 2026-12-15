import Lean_Code.Foundations.Shared.Chart
import Mathlib.Topology.MetricSpace.Isometry

/-! R1 §7. Statement of the *missing* special case of Bonk–Kleiner–Merenkov
1.4 in dimension three. The relative topology is that of the hyperboloid.
All metric assertions use the hyperbolic distance encoded by the Lorentz
pairing. The ambient product norm is used only for topology. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

abbrev H := {x : V4 // lorentz x x = -1 ∧ 0 < x 0}
abbrev Space := Fin 3 → ℝ

def Distance (d : H → H → ℝ) : Prop :=
  ∀ x y, 0 ≤ d x y ∧ Real.cosh (d x y) = -lorentz x.val y.val

def klein (x : H) : Space := fun i => x.val i.succ / x.val 0

def ideal (K : Set H) : Set Space :=
  {u | u ∈ closure (klein '' K) ∧ (∑ i, u i ^ 2) = 1}

/-- Vanishing two-dimensional content on the sphere using chordal balls.
Only compact ideal sets are needed here. -/
def NullAtInfinity (K : Set H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (u : Fin n → Space) (r : Fin n → ℝ),
    (∀ i, 0 < r i ∧ r i < ε ∧ (∑ j, u i j ^ 2) = 1) ∧
    (∀ x ∈ ideal K, ∃ i, (∑ j, (x j - u i j)^2) < r i ^ 2) ∧
    (∑ i, r i^2) < ε

def plane (n : V4) : Set H := {x | lorentz x.val n = 0}

/-- Hyperbolic convexity means ordinary convexity of the Klein image. -/
structure Domain (K : Set H) : Prop where
  closed : IsClosed K
  convex : Convex ℝ (klein '' K)
  inside : (interior K).Nonempty
  boundary : (frontier K).Nonempty
  planes : ∃ (I : Type) (n : I → V4), (∀ i, lorentz (n i) (n i) = 1) ∧
    frontier K = ⋃ i, plane (n i) ∧ Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j)))

def Quasi (d : H → H → ℝ) (K : Set H) (f : H → H) : Prop :=
  Set.MapsTo f K K ∧ ∃ L C : ℝ, 1 ≤ L ∧ 0 ≤ C ∧
    (∀ x ∈ K, ∀ y ∈ K, d x y / L - C ≤ d (f x) (f y) ∧
      d (f x) (f y) ≤ L * d x y + C) ∧
    ∀ y ∈ K, ∃ x ∈ K, d (f x) y ≤ C

def Approximation (d : H → H → ℝ) (K : Set H) (f : H → H) : Prop :=
  ∃ G : H ≃ H, (∀ x y, d (G x) (G y) = d x y) ∧ G '' K = K ∧
    ∃ B : ℝ, ∀ x ∈ K, d (G x) (f x) ≤ B

/-- Open obligation. Only K = K' and ambient dimension three are requested.
In particular the conclusion does not assert equality with f. -/
def BKM : Prop :=
  ∀ (d : H → H → ℝ) (K : Set H), Distance d → Domain K → NullAtInfinity K →
    ∀ f : H → H, Quasi d K f → Approximation d K f

variable {d : H → H → ℝ} {K : Set H} {f : H → H}

theorem quasi_of_bilipschitz (hd : ∀ x ∈ K, d x x = 0) (onto : f '' K = K)
    {L : ℝ} (hL : 1 ≤ L)
    (bounds : ∀ x ∈ K, ∀ y ∈ K, d x y ≤ L * d (f x) (f y) ∧
      d (f x) (f y) ≤ L * d x y) :
    Quasi d K f := by
  refine ⟨fun x hx => onto ▸ Set.mem_image_of_mem f hx, L, 0, hL, le_rfl, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨h, h'⟩ := bounds x hx y hy
    rw [sub_zero, add_zero, div_le_iff₀ (by linarith : 0 < L), mul_comm (d (f x) (f y))]
    exact ⟨h, h'⟩
  · intro y hy
    obtain ⟨x, hx, he⟩ : y ∈ f '' K := onto.symm ▸ hy
    exact ⟨x, hx, by rw [he, hd y hy]⟩

/-- Every named plane is at finite distance from its *specified* image,
with the very same constant in both directions. -/
theorem named_planes {I : Type} (P Q : I → Set H)
    (inc : ∀ i, P i ⊆ K) (marked : ∀ i, f '' P i = Q i)
    (approx : Approximation d K f) :
    ∃ G : H ≃ H, (∀ x y, d (G x) (G y) = d x y) ∧ G '' K = K ∧
      ∃ B : ℝ, ∀ i,
        (∀ x ∈ G '' P i, ∃ y ∈ Q i, d x y ≤ B) ∧
        (∀ y ∈ Q i, ∃ x ∈ G '' P i, d x y ≤ B) := by
  obtain ⟨G, hG, hK, B, hB⟩ := approx
  refine ⟨G, hG, hK, B, fun i => ?_⟩
  rw [← marked i]
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨f u, ⟨u, hu, rfl⟩, hB u (inc i hu)⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨G u, ⟨u, hu, rfl⟩, hB u (inc i hu)⟩

/-- Closest points on the two prescribed hyperplanes. -/
def Foot (d : H → H → ℝ) (A B : Set H) (x y : H) : Prop :=
  x ∈ A ∧ y ∈ B ∧ ∀ u ∈ A, ∀ v ∈ B, d x y ≤ d u v

/-- Once exact plane matching and uniqueness of the common perpendicular are
available, a single argument handles all twelve ordered corners. -/
theorem map_feet {I : Type} (P Q : I → Set H) (a b : I → I → H) (G : H ≃ H)
    (hG : ∀ x y, d (G x) (G y) = d x y) (matchP : ∀ i, G '' P i = Q i)
    (foot : ∀ i j, i ≠ j → Foot d (P i) (P j) (a i j) (a j i))
    (unique : ∀ i j, i ≠ j → ∀ x y, Foot d (Q i) (Q j) x y → x = b i j) :
    ∀ i j, i ≠ j → G (a i j) = b i j := by
  intro i j hij
  obtain ⟨hi,hj,he⟩ := foot i j hij
  apply unique i j hij _ (G (a j i))
  rw [← matchP i, ← matchP j]
  refine ⟨⟨_,hi,rfl⟩, ⟨_,hj,rfl⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [hG, hG]
  exact he _ hu _ hv

def normalize (v : V4) : V4 := (Real.sqrt (-lorentz v v))⁻¹ • v

/-- Vertices of each cell and flag coordinates are indexed by actual
occurrences. Their order is part of the mark. -/
def flagPoint {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (v : ∀ i, J i → V4) (t : I → ℝ) : V4 :=
  normalize (∑ i, t i • normalize (∑ j, v i j))

theorem map_flag {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {v w : ∀ i, J i → V4} (G : V4 →ₗ[ℝ] V4)
    (hG : ∀ x, lorentz (G x) (G x) = lorentz x x)
    (hv : ∀ i j, G (v i j) = w i j) (t : I → ℝ) :
    G (flagPoint v t) = flagPoint w t := by
  have hn (x) : G (normalize x) = normalize (G x) := by
    simp only [normalize, map_smul, hG]
  simp only [flagPoint, hn, map_sum, map_smul, hv]

/-- If all developed points have marked flag coordinates, the ambient
Lorentz map and the prescribed transformation agree at every point.
The same simplex coefficients t occur on both sides. -/
theorem pointwise_of_flags {Z : Type} (dev : Z → H) (g : Z → Z)
    (G : H ≃ H) (A : V4 →ₗ[ℝ] V4)
    (hA : ∀ x, lorentz (A x) (A x) = lorentz x x)
    (lin : ∀ x, (G x).val = A x.val)
    (flags : ∀ z, ∃ (I : Type) (_ : Fintype I) (J : I → Type) (_ : ∀ i, Fintype (J i))
        (v w : ∀ i, J i → V4) (t : I → ℝ),
        (dev z).val = flagPoint v t ∧ (dev (g z)).val = flagPoint w t ∧
        ∀ i j, A (v i j) = w i j) :
    ∀ z, G (dev z) = dev (g z) := by
  intro z
  obtain ⟨I, hI, J, hJ, v, w, t, hv, hw, hc⟩ := flags z
  apply Subtype.ext
  rw [lin, hv, hw, map_flag A hA hc]

theorem isometry_of_agreement {Z : Type} [MetricSpace Z] (dev : Z → H)
    (isodev : ∀ x y, d (dev x) (dev y) = dist x y) (g : Z → Z)
    (G : H ≃ H) (isoG : ∀ x y, d (G x) (G y) = d x y)
    (agrees : ∀ z, G (dev z) = dev (g z)) : Isometry g := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [← isodev, ← agrees, ← agrees, isoG, isodev]

end
end CFMP7.Descent.Rigidity


