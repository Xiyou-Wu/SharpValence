import Lean_Code.Proofs.Quant.Omega

/-! Midpoint visual coordinates. For the standard poles with positive
third coordinate at A, stereographic projection has scale t+s and poles
0, infinity. The scale of a wall center is (t+s)/(n₀+n₃). -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

namespace Poles
variable (p : Poles n a b)

def scale := p.vec a 0 + p.vec a 3

def radius (c : W) : ℝ :=
  if Off a b c then p.scale / (p.vec c 0 + p.vec c 3) else 1

def screen (q : V4) : ℂ :=
  ((p.scale / (√(q 1^2 + q 2^2 + q 3^2) + q 3) : ℝ) : ℂ) * rayOf q

theorem scale_pos : 0 < p.scale :=
  add_pos p.time p.aligned.4.1

theorem off_sep (hn : WallNormals n) (h : Off a b c) :
    0 < p.vec c 0 + p.vec c 3 ∧ 0 < p.vec c 0 - p.vec c 3 := by
  let x := p.vec a
  let y := p.vec b
  let z := p.vec c
  have hh : Ball.Aligned x y := p.aligned
  obtain ⟨hx,hy,⟨a1,a2,b1,b2⟩,⟨h0,h1⟩,he⟩ := hh
  have hxz : lorentz z x ≤ -1 := (p.iso _ _).trans_le (hn.2 _ _ h.1).1
  have hyz : lorentz z y ≤ -1 := (p.iso _ _).trans_le (hn.2 _ _ h.2).1
  have hp : 0 < x 0 := p.time
  simp [lorentz,a1,a2,b1,b2,← he] at hx hy hxz hyz
  have he3 : y 3 = -x 3 := by nlinarith only [hx,hy,h0,h1]
  rw [he3] at hyz
  have hz : 0 < z 0 := pos_of_mul_pos_right (by linarith : 0 < x 0 * z 0) hp.le
  have hm : x 0 < x 3 := by nlinarith only [hx,hp,h0]
  have hw := mul_lt_mul_of_pos_right hm hz
  change 0 < z 0 + z 3 ∧ 0 < z 0 - z 3
  constructor
  · exact pos_of_mul_pos_right (by linarith : 0 < x 3 * (z 0 + z 3)) h0.le
  · exact pos_of_mul_pos_right (by linarith : 0 < x 3 * (z 0 - z 3)) h0.le

theorem radius_pos (hn : WallNormals n) (i : W) : 0 < p.radius i := by
  unfold radius
  split
  · exact div_pos p.scale_pos (p.off_sep hn ‹_›).1
  · exact one_pos

theorem screen_pos {q : V4} (h : rayOf q ≠ 0) :
    0 < p.scale / (√(q 1^2 + q 2^2 + q 3^2) + q 3) := by
  have hp : 0 < q 1^2 + q 2^2 := by
    by_contra! h'
    have h1 : q 1 = 0 := by nlinarith
    have h2 : q 2 = 0 := by nlinarith
    exact h (Complex.ext h1 h2)
  apply div_pos p.scale_pos
  have hs := Real.sq_sqrt (show 0 ≤ q 1^2 + q 2^2 + q 3^2 by positivity)
  nlinarith [Real.sqrt_nonneg (q 1^2 + q 2^2 + q 3^2)]

theorem disk (hn : WallNormals n) (hc : Off a b c) (q : V4)
    (ht : |q 3| < q 0) (hd : lorentz q (p.vec c) = 0) :
    0 < (p.screen q / center p p.radius c).re := by
  obtain ⟨hp,hm⟩ := p.off_sep hn hc
  obtain ⟨l,r⟩ := abs_lt.mp ht
  have h : 0 < q 1 * p.vec c 1 + q 2 * p.vec c 2 := by
    unfold lorentz at hd
    linarith only [hd,mul_pos hp (sub_pos.mpr r),mul_pos hm (by linarith : 0 < q 0+q 3)]
  have hq : rayOf q ≠ 0 := by
    intro e
    have h1 : q 1 = 0 := congrArg Complex.re e
    have h2 : q 2 = 0 := congrArg Complex.im e
    simp [h1,h2] at h
  have hz : center p p.radius c ≠ 0 := by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (p.radius_pos hn _).ne')
    intro e
    have h1 : p.vec c 1 = 0 := congrArg Complex.re e
    have h2 : p.vec c 2 = 0 := congrArg Complex.im e
    simp [h1,h2] at h
  rw [Complex.div_re,← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hz)
  simp only [screen,center,ray,rayOf,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  convert mul_pos (mul_pos (p.screen_pos hq) (p.radius_pos hn c)) h using 1
  ring

theorem edge (g : Tiled t a b) (f : FaceAt t a b c d d)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : 0 < r + s) :
    Sector (center p p.radius c) (center p p.radius d)
      (p.screen (r • p.vec c + s • p.vec d)) := by
  let q := r • p.vec c + s • p.vec d
  have eq : rayOf q = (r:ℂ)*p.ray c + (s:ℂ)*p.ray d := by
    apply Complex.ext <;> simp [q,ray,rayOf]
  have hq : rayOf q ≠ 0 := by
    rw [eq]
    simpa using no_pole g p f hr hs le_rfl (show 0 < r + s + 0 by linarith)
  let k := p.scale / (√(q 1^2 + q 2^2 + q 3^2) + q 3)
  have hk : 0 < k := p.screen_pos hq
  have hc := p.radius_pos g.hn c
  have hd := p.radius_pos g.hn d
  refine ⟨k*r/p.radius c,k*s/p.radius d,by positivity,by positivity,?_,?_⟩
  · rcases hr.eq_or_lt with h'|h'
    · subst r
      have : 0 < s := by linarith
      positivity
    · positivity
  change (k:ℂ)*rayOf q = _
  rw [eq]
  unfold center
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne',Complex.ofReal_ne_zero.mpr hd.ne']

end Poles
end CFMPA.Quant.Axis
