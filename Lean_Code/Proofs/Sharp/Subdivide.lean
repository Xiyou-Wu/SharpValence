import Lean_Code.Proofs.Sharp.Surface

/-! R2 Lemma 7.2, a second argument by a finite common triangulation.
No analytic Gauss–Bonnet or area integral is used here. Every elementary
cut either introduces a new vertex on a side (two parts, new angles sum
to π) or in the interior (three parts, new angles sum to 2π).
The target triangles are counted with multiplicity on the source. -/
noncomputable section
namespace CFMPA.Sharp
open Real
open scoped Classical

variable {F V S G Y : Type}

/-- Cut a triangle into a finite family of small triangles indexed by S.
The parameter at a node is the sum of its three interior angles. -/
inductive Cuts (a : S → ℝ) : Finset S → ℝ → Prop
  | triangle (s : S) : Cuts a {s} (a s)
  | side {u v : Finset S} {x y z : ℝ} (hu : Cuts a u x) (hv : Cuts a v y)
      (hd : Disjoint u v) (hs : x + y = z + π) : Cuts a (u ∪ v) z
  | center {u v w : Finset S} {x y z t : ℝ}
      (hu : Cuts a u x) (hv : Cuts a v y) (hw : Cuts a w z)
      (hd : Disjoint u v) (he : Disjoint (u ∪ v) w)
      (hs : x + y + z = t + 2*π) : Cuts a (u ∪ v ∪ w) t

theorem cuts_defect {a : S → ℝ} {D : Finset S} {α : ℝ} (h : Cuts a D α) :
    ∑ s ∈ D, (π - a s) = π - α := by
  induction h with
  | triangle s => simp
  | side _ _ hd hs ih ik =>
    rw [Finset.sum_union hd,ih,ik]
    linarith
  | center _ _ _ hd he hs ih ik il =>
    rw [Finset.sum_union he,Finset.sum_union hd,ih,ik,il]
    linarith

variable [Fintype F] [Fintype V] [Fintype S] [Fintype G] [Fintype Y]

theorem total_defect (u : Dart G → Y) (φ : Dart G → ℝ) (χY : ℤ)
    (hy : 2*χY = 2*(Fintype.card Y : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex u φ y = 2*π) :
    ∑ g, (π - ∑ j, φ (g,j)) = -2 * π * χY := by
  have H : (2:ℝ)*χY = 2*(Fintype.card Y : ℝ) - Fintype.card G := by exact_mod_cast hy
  rw [Finset.sum_sub_distrib,sum_corners u φ]
  simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linear_combination π*H

def byFace (p : S → G) (g : G) : Finset S :=
  Finset.univ.filter (fun s => p s = g)

theorem signed_multiplicity (p : S → G) (σ : S → ℝ) (d : ℤ)
    (hdeg : ∀ g, ∑ s ∈ byFace p g, σ s = d) (D : G → ℝ) :
    ∑ s, σ s * D (p s) = d * ∑ g, D g := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := p)
    (fun _ _ => Finset.mem_univ _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hdeg g,Finset.sum_mul]
  exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]

theorem degree_by_cuts (q : S → F) (p : S → G)
    (η : F → ℝ) (θ : Dart F → ℝ) (u : Dart G → Y) (φ : Dart G → ℝ) (d χY : ℤ)
    (hy : 2*χY = 2*(Fintype.card Y : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex u φ y = 2*π)
    (hdeg : ∀ g, ∑ s ∈ byFace p g, η (q s) = d)
    (hc : ∀ f, Cuts (fun s => ∑ j, φ (p s,j)) (byFace q f) (∑ i, θ (f,i))) :
    ∑ f, η f * (π - ∑ i, θ (f,i)) = -2 * π * d * χY := by
  have e := signed_multiplicity p (fun s => η (q s)) d hdeg (fun g => π - ∑ j, φ (g,j))
  rw [total_defect u φ χY hy ht,← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := q) (fun _ _ => Finset.mem_univ _)] at e
  refine Eq.trans ?_ (e.trans (by ring))
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← cuts_defect (hc f),Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]

theorem surface_by_cuts (v : Dart F → V) (next : Equiv.Perm (Dart F))
    (hv : ∀ j, v (next j) = v j) (r : Dart F → Angle)
    (q : S → F) (p : S → G) (η : F → ℝ) (θ : Dart F → ℝ)
    (hs : ∀ f, η f = 1 ∨ η f = -1)
    (hr : ∀ j, ((η j.1 * θ j : ℝ) : Angle) = r (next j) - r j)
    (u : Dart G → Y) (φ : Dart G → ℝ) (d χX χY : ℤ)
    (hx : 2*χX = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hy : 2*χY = 2*(Fintype.card Y : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex u φ y = 2*π)
    (hdeg : ∀ g, ∑ s ∈ byFace p g, η (q s) = d)
    (hc : ∀ f, Cuts (fun s => ∑ j, φ (p s,j)) (byFace q f) (∑ i, θ (f,i))) :
    ∃ k : V → ℤ, (∀ x, atVertex v (fun j => η j.1 * θ j) x = 2*π*k x) ∧
      (reversals η : ℤ) + ∑ x, (k x - 1) = d*χY - χX := by
  choose k hk using winding_integer v next hv r (fun j => η j.1 * θ j) hr
  refine ⟨k,hk,turn_area v _ k hk η (fun f => π - ∑ i, θ (f,i)) hs ?_
    d χX χY hx (degree_by_cuts q p η θ u φ d χY hy ht hdeg hc)⟩
  intro f
  simp only [← Finset.mul_sum]
  ring

end CFMPA.Sharp
