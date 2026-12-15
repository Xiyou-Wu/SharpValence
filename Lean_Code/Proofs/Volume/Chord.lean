import Lean_Code.Proofs.Volume.TangentRay

/-! R2 Lemma 7.2. Chords in the parabolic model and their affine bounds. -/
noncomputable section
namespace CFMPA.HalfPlane.Parabolic
open Real Set

def line (g : Arc) (x : ℝ) := 2*g.center*x + (g.radius^2-g.center^2)
def chord (g : Arc) (x : ℝ) : XY := (x,line g x)

variable {a b c x y : ℝ} {S : Set XY} {g h k : Arc}

theorem graph (hg : 0 < g.height x) : line g x = x^2 + g.height x^2 := by
  rw [g.hsq hg,line]
  ring

theorem affine (g : Arc) (x y r s : ℝ) (he : r+s = 1) :
    line g (r*x+s*y) = r*line g x+s*line g y := by
  unfold line
  linear_combination -(g.radius^2-g.center^2)*he

theorem interpolate {A B C : XY} (ha : A ∈ convexHull ℝ S) (hb : B ∈ convexHull ℝ S)
    (hlt : a < b) (hx : x ∈ Icc a b)
    (he : (b-x) • A + (x-a) • B = (b-a) • C) : C ∈ convexHull ℝ S := by
  have hd := sub_pos.mpr hlt
  have e : (b-a)⁻¹*(b-x)+(b-a)⁻¹*(x-a) = 1 := by field_simp; ring
  have hu := convex_convexHull ℝ S ha hb
    (mul_nonneg (inv_nonneg.mpr hd.le) (sub_nonneg.mpr hx.2))
    (mul_nonneg (inv_nonneg.mpr hd.le) (sub_nonneg.mpr hx.1)) e
  rw [mul_smul,mul_smul,← smul_add,he,inv_smul_smul₀ hd.ne'] at hu
  exact hu

theorem chord_mem (ha : chord g a ∈ convexHull ℝ S) (hb : chord g b ∈ convexHull ℝ S)
    (hlt : a < b) (hx : x ∈ Icc a b) : chord g x ∈ convexHull ℝ S := by
  apply interpolate ha hb hlt hx
  ext <;> simp [chord,line] <;> ring

theorem between {u v : ℝ} (ha : (x,u) ∈ convexHull ℝ S) (hb : (x,v) ∈ convexHull ℝ S)
    (hy : y ∈ Icc u v) : (x,y) ∈ convexHull ℝ S := by
  rcases (hy.1.trans hy.2).eq_or_lt with he|hlt
  · rw [le_antisymm hy.2 (he ▸ hy.1)]
    exact hb
  apply interpolate ha hb hlt hy
  ext <;> simp <;> ring

theorem xRange {z : XY} (hz : z ∈ convexHull ℝ S)
    (hs : ∀ p ∈ S, p.1 ∈ Icc a b) : z.1 ∈ Icc a b := by
  refine convexHull_min (t := {p : XY | p.1 ∈ Icc a b}) (fun p h => hs p h) ?_ hz
  intro u hu v hv r s hr hs he
  exact convex_Icc a b (show u.1 ∈ Icc a b from hu) (show v.1 ∈ Icc a b from hv) hr hs he

theorem lower {z : XY} (hz : z ∈ convexHull ℝ S)
    (hs : ∀ p ∈ S, line g p.1 ≤ p.2) : line g z.1 ≤ z.2 := by
  refine convexHull_min (t := {p : XY | line g p.1 ≤ p.2}) (fun p h => hs p h) ?_ hz
  intro u hu v hv r s hr hs he
  change line g (r*u.1+s*v.1) ≤ r*u.2+s*v.2
  rw [affine g _ _ _ _ he]
  exact add_le_add (mul_le_mul_of_nonneg_left hu hr) (mul_le_mul_of_nonneg_left hv hs)

theorem upper {z : XY} (hz : z ∈ convexHull ℝ S)
    (hs : ∀ p ∈ S, p.2 ≤ line g p.1) : z.2 ≤ line g z.1 := by
  refine convexHull_min (t := {p : XY | p.2 ≤ line g p.1}) (fun p h => hs p h) ?_ hz
  intro u hu v hv r s hr hs he
  change r*u.2+s*v.2 ≤ line g (r*u.1+s*v.1)
  rw [affine g _ _ _ _ he]
  exact add_le_add (mul_le_mul_of_nonneg_left hu hr) (mul_le_mul_of_nonneg_left hv hs)

theorem compare_right (hab : a < b) (hbc : b ≤ c) (he : line g a = line h a)
    (hl : line g b ≤ line h b) : line g c ≤ line h c := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  unfold line at *
  have := sub_nonneg.mpr (hab.le.trans hbc)
  linear_combination (c-a)*hl - (c-b)*he

theorem compare_left (hab : a ≤ b) (hbc : b < c) (he : line g c = line h c)
    (hl : line g b ≤ line h b) : line g a ≤ line h a := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hbc)
  unfold line at *
  have := sub_nonneg.mpr (hab.trans hbc.le)
  linear_combination (c-a)*hl - (b-a)*he

end CFMPA.HalfPlane.Parabolic

