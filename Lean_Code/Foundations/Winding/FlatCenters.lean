import Lean_Code.Foundations.Winding.TangentTransport
import Lean_Code.Foundations.Winding.PlaneCircles

/-! R2. Flat coordinates on an ordered triangular disk from combinatorial
conditions only. This stage does not yet assert global injectivity. -/
namespace CFMP7.Winding.Radii
open Real PlaneCircle
open scoped Classical
noncomputable section

variable {V : Type} {F : Finset (Tri V)} {E : V → V → Prop} {I : Finset V}

def star (F : Finset (Tri V)) (x : V) :=
  F.filter fun t => x = t.a ∨ x = t.b ∨ x = t.c

/-- Prefix sets in local link order, starting at an arbitrary ray in
each interior link and at the initial boundary ray in each boundary link. -/
structure OrderedLinks (F : Finset (Tri V)) (I : Finset V) where
  pre : V → V → Finset (Tri V)
  simple : ∀ t ∈ F, t.a ≠ t.b ∧ t.b ≠ t.c ∧ t.c ≠ t.a
  step : ∀ x y z, Wedge F x y z → ∃ t ∈ F, t.wedge x y z ∧ t ∉ pre x y ∧
    (pre x z = insert t (pre x y) ∨
      (x ∈ I ∧ pre x z = ∅ ∧ star F x = insert t (pre x y)))

theorem star_sum (F : Finset (Tri V)) (r : V → ℝ) (x : V) :
    ∑ t ∈ star F x, t.ang x r = total F x r := by
  unfold star total
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split
  · rfl
  rename_i h
  push Not at h
  simp [Tri.ang,contrib,h]

theorem OrderedLinks.turns (L : OrderedLinks F I) {r : V → ℝ}
    (ht : ∀ i ∈ I, total F i r = 2*π) : ∃ φ, Turns F r φ := by
  let a := fun x y => ∑ t ∈ L.pre x y, t.ang x r
  refine ⟨fun x y => (a x y : Angle),?_⟩
  intro x y z h
  dsimp only
  rw [← Angle.coe_add]
  obtain ⟨t,hm,hw,hn,he⟩ := L.step x y z h
  obtain ⟨hab,hbc,hca⟩ := L.simple t hm
  have hh : t.ang x r = corner (r x) (r y) (r z) := by
    rcases hw with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [Tri.ang,contrib,hab,hbc,hca,hab.symm,hbc.symm,hca.symm]
  unfold a
  rw [← hh,add_comm,← Finset.sum_insert (f := fun u : Tri V => u.ang x r) hn]
  rcases he with he|⟨hi,hz,he⟩
  · rw [he]
  rw [hz,Finset.sum_empty,← he,star_sum,ht x hi,Angle.coe_zero,Angle.coe_two_pi]

theorem move_norm (a b : ℝ) (t : Angle) :
    (move a b t).1^2 + (move a b t).2^2 = (a+b)^2 := by
  have he := sin_sq_add_cos_sq t.toReal
  rw [Angle.sin_toReal,Angle.cos_toReal] at he
  simp only [move,mul_pow,← mul_add,add_comm (t.cos^2),he,mul_one]

theorem move_area {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : Angle) :
    let u := move a b t
    let v := move a c (t+corner a b c)
    0 < u.1*v.2-u.2*v.1 := by
  have he := sin_sq_add_cos_sq t.toReal
  rw [Angle.sin_toReal,Angle.cos_toReal] at he
  simp only [move,Angle.sin_add,Angle.cos_add,Angle.sin_coe,Angle.cos_coe]
  have hs := mul_pos (mul_pos (add_pos ha hb) (add_pos ha hc)) (corner_sin_pos ha hb hc)
  linarith only [hs,congrArg (fun z => z*((a+b)*(a+c)*sin (corner a b c))) he]

theorem Counts.centers [Fintype V] (h : Counts F I) (L : OrderedLinks F I)
    (hd : DiskGraph F E) :
    ∃ p : V → PlaneCircle, (∀ i ∉ I, (p i).r = 1) ∧
      (∀ i j, E i j → gap (p i) (p j) = 0) ∧
      (∀ i j k, Wedge F i j k → 0 < area (p i) (p j) (p k)) := by
  obtain ⟨r,hr,h1,ht⟩ := h.radii
  obtain ⟨φ,hφ⟩ := L.turns ht
  obtain ⟨d,q,hd',hq⟩ := hd.develop hr hφ
  let p : V → PlaneCircle := fun i => ⟨(q i).1,(q i).2,r i,hr i⟩
  refine ⟨p,h1,?_,?_⟩
  · intro i j hij
    have e := move_norm (r j) (r i) (d j i)
    rw [← hq j i (hd.reverse i j hij),add_comm (r j)] at e
    exact sub_eq_zero.mpr e
  intro i j k hh
  have e := move_area (hr i) (hr j) (hr k) (d i j)
  rw [← hd' _ _ _ hh,← hq _ _ (hd.edge _ _ _ hh),← hq _ _
    (hd.reverse _ _ (hd.edge _ _ _ hh.rotate.rotate))] at e
  exact e

end
end CFMP7.Winding.Radii
