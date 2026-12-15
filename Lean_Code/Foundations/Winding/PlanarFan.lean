import Lean_Code.Foundations.Winding.PlanarFaces

/-! R2. A generic probe inside the outer triangle lies in a sector at
every vertex. Cut the cyclic order along the probe direction and sum
the signed changes over all oriented links. -/
namespace CFMP7.Winding.Radii
open PlaneCircle Real
open scoped Classical
noncomputable section

variable {V : Type} {p : V → PlaneCircle} {a b c q : PlaneCircle}
  {F : Finset (Tri V)} {o : Tri V}

def scalar (a b q : PlaneCircle) := (b.x-a.x)*(q.x-a.x)+(b.y-a.y)*(q.y-a.y)

def key (a q b : PlaneCircle) := arctan (scalar a b q / area a b q) +
  if 0 < area a b q then π else -π

theorem key_sign (h : 0 < area a b q) : 0 < key a q b := by
  rw [key,if_pos h]
  linarith only [Real.neg_pi_div_two_lt_arctan (scalar a b q / area a b q),Real.pi_pos]

theorem key_neg (h : area a b q < 0) : key a q b < 0 := by
  rw [key,if_neg h.not_gt]
  linarith only [Real.arctan_lt_pi_div_two (scalar a b q / area a b q),Real.pi_pos]

private theorem strict_atan {a b : ℝ} (h : a < b) : arctan a < arctan b := by
  refine lt_of_le_of_ne (arctan_mono h.le) ?_
  intro e
  apply h.ne
  simpa only [Real.tan_arctan] using congrArg Real.tan e

theorem key_increase (h : 0 < area a b c) (hb : area a b q ≠ 0) (hc : area a c q ≠ 0)
    (hn : ¬(0 < area a b q ∧ area a c q < 0)) : key a q b < key a q c := by
  have hp : 0 < (q.x-a.x)^2 + (q.y-a.y)^2 := by
    by_contra! h
    have e1 : q.x-a.x = 0 := by nlinarith [sq_nonneg (q.y-a.y)]
    have e2 : q.y-a.y = 0 := by nlinarith [sq_nonneg (q.x-a.x)]
    simp [area,e1,e2] at hb
  have he : scalar a b q * area a c q < scalar a c q * area a b q := by
    have hu := mul_pos h hp
    unfold scalar
    unfold area at *
    linarith only [hu]
  by_cases hb' : 0 < area a b q
  · have hc' : 0 < area a c q := lt_of_le_of_ne (le_of_not_gt (fun e => hn ⟨hb',e⟩)) hc.symm
    rw [key,key,if_pos hb',if_pos hc']
    exact add_lt_add_left (strict_atan ((div_lt_div_iff₀ hb' hc').mpr he)) _
  have hb'' := lt_of_le_of_ne (le_of_not_gt hb') hb
  rcases hc.lt_or_gt with hc'|hc'
  · rw [key,key,if_neg hb',if_neg hc'.not_gt]
    apply add_lt_add_left (strict_atan _)
    rw [← neg_div_neg_eq (scalar a b q),← neg_div_neg_eq (scalar a c q),
      div_lt_div_iff₀ (neg_pos.mpr hb'') (neg_pos.mpr hc')]
    simpa using he
  exact (key_neg hb'').trans (key_sign hc')

def score (p : V → PlaneCircle) (q : PlaneCircle) (x i j : V) :=
  (if i = x then key (p x) q (p j) else 0) - (if j = x then key (p x) q (p i) else 0)

def Tri.has (t : Tri V) (x : V) := x = t.a ∨ x = t.b ∨ x = t.c

theorem Tri.has_wedge {t : Tri V} {x : V} (h : t.has x) : ∃ y z, t.wedge x y z := by
  rcases h with rfl|rfl|rfl
  · exact ⟨_,_,Or.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩

theorem Tri.score_zero {t : Tri V} {x : V} (h : ¬t.has x) :
    t.sumEdges (score p q x) = 0 := by
  unfold Tri.has at h
  push Not at h
  simp [Tri.sumEdges,score,h.1.symm,h.2.1.symm,h.2.2.symm]

theorem Tri.score_eq {t : Tri V} {x y z : V} (h : t.wedge x y z) (hp : 0 < t.sign p) :
    t.sumEdges (score p q x) = key (p x) q (p y) - key (p x) q (p z) := by
  rw [Tri.wedge_sign h] at hp
  have hy : y ≠ x := by rintro rfl; simp [area] at hp
  have hz : z ≠ x := by rintro rfl; simp [area] at hp
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [Tri.sumEdges,score,hy,hz] <;> ring

def generic (p : V → PlaneCircle) (q : PlaneCircle) :=
  ∀ i j k, 0 < area (p i) (p j) (p k) → area (p i) (p j) q ≠ 0

theorem FlatDisk.sector (h : FlatDisk F o p) (x : V)
    (hg : generic p q) (hq : o.strictAt p q) :
    ∃ y z, Wedge F x y z ∧ 0 < area (p x) (p y) q ∧ area (p x) (p z) q < 0 := by
  by_contra! hn
  have neg (t : Tri V) (ht : t ∈ F) (hx : t.has x) : t.sumEdges (score p q x) < 0 := by
    obtain ⟨y,z,hw⟩ := Tri.has_wedge hx
    have hs := (h.pos t ht).trans_eq (Tri.wedge_sign hw)
    have hs' := hs
    rw [area_cycle,area_cycle (p y)] at hs'
    have hz : area (p x) (p z) q ≠ 0 := by
      rw [area_reverse (p z)]
      exact neg_ne_zero.mpr (hg _ _ _ hs')
    rw [Tri.score_eq hw (h.pos t ht)]
    exact sub_neg.mpr (key_increase hs (hg _ _ _ hs) hz
      (fun he => he.2.not_ge (hn _ _ ⟨t,ht,hw⟩ he.1)))
  obtain ⟨y,z,i,hi,hw⟩ := h.full x
  have hix : i.has x := by unfold Tri.has; unfold Tri.wedge at hw; tauto
  have total : ∑ t ∈ F, t.sumEdges (score p q x) < 0 := by
    refine Finset.sum_neg' (fun t ht => ?_) ⟨i,hi,neg i hi hix⟩
    by_cases hx : t.has x
    · exact (neg t ht hx).le
    exact (Tri.score_zero hx).le
  rw [h.bound ℝ (score p q x) (fun _ _ => by unfold score; ring)] at total
  by_cases hx : o.has x
  · obtain ⟨u,v,hw'⟩ := Tri.has_wedge hx
    rw [Tri.score_eq hw' (h.bound.sign h.pos ⟨i,hi⟩)] at total
    obtain ⟨ha,_,hb⟩ := (Tri.wedge_strict hw').mp hq
    rw [area_reverse (p x)] at hb
    exact (sub_pos.mpr ((key_neg (neg_pos.mp hb)).trans (key_sign ha))).not_gt total
  rw [Tri.score_zero hx] at total
  exact lt_irrefl _ total

end
end CFMP7.Winding.Radii
