import Lean_Code.Proofs.Sharp.Sheet

/-! Degree of a finite simplicial surface map. A reference interior
point in one target face suffices. Pairs of source sides cancel, including
folded pairs, and target connectivity propagates the signed count. -/
noncomputable section
namespace CFMPA.Sharp
open Real
open scoped Classical
variable {S G : Type}

def OrientedPairs (p : S → G) (m : Equiv.Perm (Dart S))
    (n : Equiv.Perm (Dart G)) (η : S → ℤ) : Prop :=
  ∀ j, (onDarts p (m j) = onDarts p j ∧ η (m j).1 = -η j.1) ∨
    (onDarts p (m j) = n (onDarts p j) ∧ η (m j).1 = η j.1)

def FaceConnected (n : Equiv.Perm (Dart G)) : Prop :=
  ∀ g h : G, Relation.EqvGen (fun a b => ∃ j, (n (a,j)).1 = b) g h

variable [Fintype S]
def faceDegree (p : S → G) (η : S → ℤ) (g : G) := ∑ s ∈ byFace p g, η s

private theorem weighted_darts (p : S → G) (η : S → ℤ) (i : Dart G) :
    ∑ j : Dart S, (if onDarts p j = i then η j.1 else 0) = faceDegree p η i.1 := by
  obtain ⟨g,l⟩ := i
  rw [Fintype.sum_prod_type,faceDegree,byFace,Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases e : p s = g <;> simp [onDarts,e]

theorem degree_across (p : S → G) (m : Equiv.Perm (Dart S))
    (n : Equiv.Perm (Dart G)) (η : S → ℤ)
    (hn : Function.Involutive n) (hp : OrientedPairs p m n η) (i : Dart G) :
    faceDegree p η i.1 = faceDegree p η (n i).1 := by
  let w (j : Dart S) :=
    (if onDarts p j = i then η j.1 else 0) - (if onDarts p j = n i then η j.1 else 0)
  have he (j : Dart S) : w (m j) = -w j := by
    unfold w
    rcases hp j with ⟨h,e⟩|⟨h,e⟩
    · rw [h,e]
      split_ifs <;> ring
    · have h' : n (onDarts p j) = i ↔ onDarts p j = n i := by
        rw [← n.injective.eq_iff (a := onDarts p j) (b := n i),hn]
      rw [h,e,if_congr h' rfl rfl,if_congr n.injective.eq_iff rfl rfl]
      ring
  have H := Equiv.sum_comp m w
  simp only [he,Finset.sum_neg_distrib] at H
  have h : ∑ j, w j = 0 := by omega
  unfold w at h
  rw [Finset.sum_sub_distrib,weighted_darts,weighted_darts] at h
  exact sub_eq_zero.mp h

theorem degree_constant (p : S → G) (m : Equiv.Perm (Dart S))
    (n : Equiv.Perm (Dart G)) (η : S → ℤ)
    (hn : Function.Involutive n) (hp : OrientedPairs p m n η)
    (hc : FaceConnected n) (g h : G) :
    faceDegree p η g = faceDegree p η h := by
  induction hc g h with
  | rel a b h =>
    obtain ⟨j,rfl⟩ := h
    exact degree_across p m n η hn hp (a,j)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

variable {D I Z : Type} [Fintype G] [TopologicalSpace Z] [PreconnectedSpace Z] [T2Space Z]
  [TopologicalSpace D] [CompactSpace D] [Nonempty D]

theorem connected_faces (n : Equiv.Perm (Dart G)) (side : Dart G → I → D)
    (y : G × D → Z) (hy : Function.Surjective y) (hc : ∀ g, Continuous (fun v => y (g,v)))
    (hquot : ∀ b c, y b = y c → Relation.EqvGen (alongSide n side) b c) :
    FaceConnected n := by
  let R (a b : G) := ∃ j, (n (a,j)).1 = b
  let L := Relation.EqvGen R
  have H (b c) (h : y b = y c) : L b.1 c.1 := by
    have e := hquot b c h
    clear h
    induction e with
    | rel _ _ h =>
      obtain ⟨j,u,rfl,rfl⟩ := h
      exact .rel _ _ ⟨j.2,rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  let A (P : G → Prop) := ⋃ g : {i // P i}, Set.range (fun u => y (g.val,u))
  have hA (P) : IsClosed (A P) := isClosed_iUnion_of_finite fun g =>
    (isCompact_range (hc g.val)).isClosed
  intro g h
  let P := L g
  let Q : G → Prop := fun i => ¬ P i
  have hc' : (A P)ᶜ = A Q := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨k,v⟩,rfl⟩ := hy z
      have hk : Q k := fun h => hz (Set.mem_iUnion.mpr ⟨⟨k,h⟩,v,rfl⟩)
      exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩,v,rfl⟩
    · intro hz hu
      obtain ⟨⟨a,ha⟩,u,rfl⟩ := Set.mem_iUnion.mp hz
      obtain ⟨⟨b,hb⟩,v,e⟩ := Set.mem_iUnion.mp hu
      exact ha (.trans _ _ _ hb (H _ _ e))
  let v := Classical.arbitrary D
  have hf : IsClopen (A P) := ⟨hA _,isClosed_compl_iff.mp (hc' ▸ hA Q)⟩
  have hfull : A P = Set.univ := hf.eq_univ ⟨_,Set.mem_iUnion.mpr ⟨⟨g,.refl _⟩,v,rfl⟩⟩
  obtain ⟨⟨a,ha⟩,u,e⟩ := Set.mem_iUnion.mp (show y (h,v) ∈ A P from
    hfull.symm ▸ Set.mem_univ _)
  exact .trans _ _ _ ha (H _ _ e)

variable {F V Y X : Type} [Fintype F] [Fintype V] [Fintype Y]

/-- Every hypothesis on the lifts is local except for the common finite
subdivision. The integer d is computed at an arbitrary reference face. -/
theorem signed_surface (v : Dart F → V) (next : Equiv.Perm (Dart F))
    (hv : ∀ j, v (next j) = v j) (r : Dart F → Angle)
    (q : S → F) (p : S → G) (η : F → ℤ) (θ : Dart F → ℝ)
    (hs : ∀ f, η f = 1 ∨ η f = -1)
    (hr : ∀ j, (((η j.1 : ℝ) * θ j : ℝ) : Angle) = r (next j) - r j)
    (u : Dart G → Y) (φ : Dart G → ℝ) (χX χY : ℤ)
    (hX : 2*χX = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hY : 2*χY = 2*(Fintype.card Y : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex u φ y = 2*π)
    (hc : ∀ f, Cuts (fun s => ∑ j, φ (p s,j)) (byFace q f) (∑ i, θ (f,i)))
    (m : Equiv.Perm (Dart S)) (n : Equiv.Perm (Dart G))
    (hn : Function.Involutive n) (hp : OrientedPairs p m n (η ∘ q))
    (side : Dart G → I → D) (y : G × D → Z)
    (hy : Function.Surjective y) (hcont : ∀ g, Continuous (fun v => y (g,v)))
    (hquot : ∀ b c, y b = y c → Relation.EqvGen (alongSide n side) b c)
    (g₀ : G) :
    let d := faceDegree p (η ∘ q) g₀
    (∀ g, faceDegree p (η ∘ q) g = d) ∧
    ∃ k : V → ℤ, (∀ a, atVertex v (fun j => (η j.1 : ℝ) * θ j) a = 2*π*k a) ∧
      (reversals (fun f => (η f : ℝ)) : ℤ) + ∑ a, (k a - 1) = d*χY - χX := by
  have H (g) := degree_constant p m n (η ∘ q) hn hp (connected_faces n side y hy hcont hquot) g g₀
  refine ⟨H,surface_by_cuts v next hv r q p (fun f => (η f : ℝ)) θ ?_ hr u φ _
    χX χY hX hY ht ?_ hc⟩
  · intro a; rcases hs a with e|e <;> simp [e]
  · intro g
    rw [← H g,faceDegree,Int.cast_sum]
    rfl

variable [TopologicalSpace X] [CompactSpace X]

theorem signed_surface_homeo (v : Dart F → V) (next : Equiv.Perm (Dart F))
    (hv : ∀ j, v (next j) = v j) (r : Dart F → Angle)
    (q : S → F) (p : S → G) (η : F → ℤ) (θ : Dart F → ℝ)
    (hs : ∀ f, η f = 1 ∨ η f = -1)
    (hr : ∀ j, (((η j.1 : ℝ) * θ j : ℝ) : Angle) = r (next j) - r j)
    (u : Dart G → Y) (φ : Dart G → ℝ) (χ : ℤ)
    (hX : 2*χ = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hY : 2*χ = 2*(Fintype.card Y : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex u φ y = 2*π)
    (hc : ∀ f, Cuts (fun s => ∑ j, φ (p s,j)) (byFace q f) (∑ i, θ (f,i)))
    (m : Equiv.Perm (Dart S)) (n : Equiv.Perm (Dart G))
    (hm : ∀ j, m j ≠ j) (hn : Function.Involutive n) (hp : OrientedPairs p m n (η ∘ q))
    (side : Dart G → I → D) (x : S × D → X) (y : G × D → Z)
    (hx : Function.Surjective x) (hy : Function.Surjective y)
    (hcont : ∀ g, Continuous (fun v => y (g,v)))
    (hglue : ∀ (j : Dart S) (u : I),
      x (j.1,side (onDarts p j) u) = x ((m j).1,side (onDarts p (m j)) u))
    (hquot : ∀ b c, y b = y c → Relation.EqvGen (alongSide n side) b c)
    (f : X → Z) (hf : Continuous f)
    (hmap : ∀ s v, f (x (s,v)) = y (p s,v))
    (hpos : ∀ a, 0 < atVertex v (fun j => (η j.1 : ℝ) * θ j) a)
    (g₀ : G) (hd : faceDegree p (η ∘ q) g₀ = 1) :
    (∀ a, η a = 1) ∧ (∀ b, atVertex v (fun j => (η j.1 : ℝ) * θ j) b = 2*π) ∧
      ∃ e : X ≃ₜ Z, ⇑e = f := by
  have H (g) := (degree_constant p m n (η ∘ q) hn hp
    (connected_faces n side y hy hcont hquot) g g₀).trans hd
  have hd' (g) : ∑ s ∈ byFace p g, (η (q s) : ℝ) = 1 := by
    exact_mod_cast (show ∑ s ∈ byFace p g, η (q s) = 1 from H g)
  obtain ⟨hη,he⟩ := surface_homeomorphism v next hv r q p (fun f => (η f : ℝ)) θ
    (by intro a; rcases hs a with e|e <;> simp [e]) hr u φ χ hX hY ht hd' hc hpos m n hm
    (fun j => (hp j).imp And.left And.left) side x y hx hy hglue hquot f hf hmap
  exact ⟨fun a => by simpa using hη a,he⟩

end CFMPA.Sharp
