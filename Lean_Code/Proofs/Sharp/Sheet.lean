import Lean_Code.Proofs.Sharp.Subdivide

/-! R2 Lemma 7.2, the one-sheet consequence for a common subdivision.
The source sides are numbered by the corresponding target sides. Target
points are the quotient by side gluings. Folds are allowed over a single
target side, including two distinct local sides of one global face. -/
noncomputable section
namespace CFMPA.Sharp
open Real
open scoped Classical
variable {F V S G Y X Z D I : Type}

def onDarts (p : S → G) (j : Dart S) : Dart G := (p j.1,j.2)

/-- The side parametrizations are chosen once per target edge, so that
the two incident sides contain the same point at the same parameter. -/
def alongSide (n : Equiv.Perm (Dart G)) (side : Dart G → I → D)
    (x y : G × D) : Prop :=
  ∃ (j : Dart G) (u : I),
    x = (j.1,side j u) ∧ y = ((n j).1,side (n j) u)

theorem one_sheet [Fintype S] (p : S → G)
    (hdeg : ∀ g, (byFace p g).card = 1) : Function.Bijective p := by
  have H (g) := Finset.card_eq_one.mp (hdeg g)
  have he (g s) : p s = g ↔ s = (H g).choose := by
    have H' := Finset.ext_iff.mp (H g).choose_spec s
    simpa [byFace] using H'
  exact ⟨fun s t h => ((he _ _).mp h).trans ((he _ _).mp rfl).symm,
    fun g => ⟨_,(he g _).mpr rfl⟩⟩

variable [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace X] [T2Space Z]

theorem quotient_sheet (p : S → G) (hp : Function.Bijective p)
    (m : Equiv.Perm (Dart S)) (n : Equiv.Perm (Dart G))
    (hm : ∀ j, m j ≠ j)
    (hpairs : ∀ j, onDarts p (m j) = onDarts p j ∨
      onDarts p (m j) = n (onDarts p j))
    (side : Dart G → I → D) (x : S × D → X) (y : G × D → Z)
    (hx : Function.Surjective x) (hy : Function.Surjective y)
    (hglue : ∀ (j : Dart S) (u : I),
      x (j.1,side (onDarts p j) u) = x ((m j).1,side (onDarts p (m j)) u))
    (hquot : ∀ b c, y b = y c → Relation.EqvGen (alongSide n side) b c)
    (f : X → Z) (hf : Continuous f)
    (hmap : ∀ s v, f (x (s,v)) = y (p s,v)) :
    ∃ e : X ≃ₜ Z, ⇑e = f := by
  let e := Equiv.ofBijective p hp
  let inv (b : G × D) := x (e.symm b.1,b.2)
  have he (j : Dart S) : onDarts p (m j) = n (onDarts p j) := by
    refine (hpairs j).resolve_left ?_
    intro h
    exact hm j (Prod.ext (hp.1 (congrArg Prod.fst h)) (congrArg (fun q : Dart G => q.2) h))
  have hi (j : Dart G) (u : I) :
      inv (j.1,side j u) = inv ((n j).1,side (n j) u) := by
    let i : Dart S := (e.symm j.1,j.2)
    have h : onDarts p i = j := Prod.ext (e.apply_symm_apply _) rfl
    have h' : (m i).1 = e.symm (n j).1 := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact congrArg Prod.fst ((he i).trans (congrArg n h))
    have hg := hglue i u
    rw [he,h,h'] at hg
    exact hg
  have H (b c) (h : y b = y c) : inv b = inv c := by
    have R := hquot b c h
    clear h
    induction R with
    | rel _ _ h => obtain ⟨j,u,rfl,rfl⟩ := h; exact hi j u
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have hj : Function.Injective f := by
    intro a b hab
    obtain ⟨⟨s,v⟩,rfl⟩ := hx a
    obtain ⟨⟨t,w⟩,rfl⟩ := hx b
    rw [hmap,hmap] at hab
    have h := H _ _ hab
    change x (e.symm (e s),v) = x (e.symm (e t),w) at h
    rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨⟨g,v⟩,rfl⟩ := hy b
    obtain ⟨s,rfl⟩ := hp.2 g
    exact ⟨_,hmap s v⟩
  exact ⟨(Equiv.ofBijective f ⟨hj,hs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap,rfl⟩

theorem surface_homeomorphism [Fintype F] [Fintype V] [Fintype S] [Fintype G] [Fintype Y]
    (v : Dart F → V) (next : Equiv.Perm (Dart F))
    (hv : ∀ j, v (next j) = v j) (r : Dart F → Angle)
    (q : S → F) (p : S → G) (η : F → ℝ) (θ : Dart F → ℝ)
    (hs : ∀ f, η f = 1 ∨ η f = -1)
    (hr : ∀ j, ((η j.1 * θ j : ℝ) : Angle) = r (next j) - r j)
    (u : Dart G → Y) (φ : Dart G → ℝ) (χ : ℤ)
    (hX : 2*χ = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hY : 2*χ = 2*(Fintype.card Y : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex u φ y = 2*π)
    (hdeg : ∀ g, ∑ s ∈ byFace p g, η (q s) = 1)
    (hc : ∀ f, Cuts (fun s => ∑ j, φ (p s,j)) (byFace q f) (∑ i, θ (f,i)))
    (hpos : ∀ a, 0 < atVertex v (fun j => η j.1 * θ j) a)
    (m : Equiv.Perm (Dart S)) (n : Equiv.Perm (Dart G))
    (hm : ∀ j, m j ≠ j)
    (hpairs : ∀ j, onDarts p (m j) = onDarts p j ∨
      onDarts p (m j) = n (onDarts p j))
    (side : Dart G → I → D) (x : S × D → X) (y : G × D → Z)
    (hx : Function.Surjective x) (hy : Function.Surjective y)
    (hglue : ∀ (j : Dart S) (u : I),
      x (j.1,side (onDarts p j) u) = x ((m j).1,side (onDarts p (m j)) u))
    (hquot : ∀ b c, y b = y c → Relation.EqvGen (alongSide n side) b c)
    (f : X → Z) (hf : Continuous f)
    (hmap : ∀ s v, f (x (s,v)) = y (p s,v)) :
    (∀ a, η a = 1) ∧ (∀ b, atVertex v (fun j => η j.1 * θ j) b = 2*π) ∧
      ∃ e : X ≃ₜ Z, ⇑e = f := by
  obtain ⟨k,hk,h⟩ := surface_by_cuts v next hv r q p η θ hs hr u φ 1 χ χ hX hY ht
    (by simpa using hdeg) hc
  have hp (a) : 0 < k a := by
    have H := hpos a
    rw [hk] at H
    exact_mod_cast pos_of_mul_pos_right H (by positivity)
  obtain ⟨hη,h1⟩ := no_reversals η hs k hp (by simpa using h)
  have he (g) : (byFace p g).card = 1 := by
    have H := hdeg g
    simp [hη] at H
    exact H
  exact ⟨hη,fun b => by rw [hk,h1]; simp,
    quotient_sheet p (one_sheet p he) m n hm hpairs side x y hx hy hglue hquot f hf hmap⟩

end CFMPA.Sharp
