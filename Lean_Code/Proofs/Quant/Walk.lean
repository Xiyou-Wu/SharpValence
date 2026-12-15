import Lean_Code.Proofs.Quant.Visual

/-! R2 §4, angular walks with arbitrary disk representatives. Instead of
forcing passages through the centers at intermediate vertices we retain the
two endpoint offsets in the real variation and cancel them when joining.
The projections of the end arcs can include the two completion segments. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

namespace Poles
variable (p : Poles n a b)

def z := center p p.radius

def Wall (c : W) (u : ℂ) : Prop :=
  ∃ q, |q 3| < q 0 ∧ lorentz q (p.vec c) = 0 ∧ u = p.screen q

def Arc (c : W) (w : ℂ) : Prop :=
  ∃ u, p.Wall c u ∧ ∃ t, w = chord (p.z c) u t

def Segment (c d : W) (w : ℂ) : Prop :=
  ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 < r+s ∧ w = p.screen (r • p.vec c+s • p.vec d)

theorem chord_re {x u : ℂ} (h : 0 < (u/x).re) (t : I) :
    0 < (chord x u t / x).re := by
  have hx : x ≠ 0 := by intro e; simp [e] at h
  change 0 < ((((1-(t:ℝ) : ℝ) : ℂ) * x + ((t:ℝ) : ℂ) * u) / x).re
  rw [add_div,mul_div_cancel_right₀ _ hx,mul_div_assoc,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  rcases t.2.1.eq_or_lt with he|he
  · rw [← he]; norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos he h)

theorem arc_re (hn : WallNormals n) (hc : Off a b c) {w} (h : p.Arc c w) :
    0 < (w/p.z c).re := by
  obtain ⟨u,⟨q,hq,hl,rfl⟩,s,rfl⟩ := h
  exact chord_re (p.disk hn hc q hq hl) s

inductive Walk (t : J → Tile n) :
    W → W → ∀ {x y : ℂ}, Path x y → Prop
  | start {c d x u v y} {l : Path x u} {m : Path u v} {r : Path v y}
      (f : FaceAt t a b c d d) (hl : ∀ i, p.Arc c (l i))
      (hm : ∀ i, p.Segment c d (m i)) (hr : ∀ i, p.Arc d (r i)) :
      Walk t c d ((l.trans m).trans r)
  | split {c w d x v y} {γ : Path x v} {η : Path v y}
      (f : FaceAt t a b c w d)
      (l : Walk t c w γ) (r : Walk t w d η) :
      Walk t c d (γ.trans η)

theorem along (g : Tiled t a b) {x y} {γ : Path x y}
    (h : p.Walk t c d γ) : (∀ u, γ u ≠ 0) ∧
    variation γ = (p.z d/p.z c).arg + (y/p.z d).arg - (x/p.z c).arg := by
  induction h with
  | @start c d x u v y l m r f hl hm hr =>
    have ht : Triangle (p.z c) (p.z d) (p.z d) := face_triangle g p (p.radius_pos g.hn) f
    have hs (i) : Sector (p.z c) (p.z d) (m i) := by
      obtain ⟨r,s,hr,hs,h,e⟩ := hm i
      rw [e]
      exact p.edge g f hr hs h
    have sl (i) := Complex.mem_slitPlane_iff.mpr (Or.inl (p.arc_re g.hn f.1 (hl i)))
    have sr (i) := Complex.mem_slitPlane_iff.mpr (Or.inl (p.arc_re g.hn f.2.1 (hr i)))
    have sm (i) := ht.slit_of_sector (hs i)
    have hl' (i) : l i ≠ 0 := fun h => Complex.slitPlane_ne_zero (sl i) (by simp [h])
    have hr' (i) : r i ≠ 0 := fun h => Complex.slitPlane_ne_zero (sr i) (by simp [h])
    have hm' (i) : m i ≠ 0 := fun h => Complex.slitPlane_ne_zero (sm i) (by simp [h])
    have hv : Sector (p.z c) (p.z d) v := by simpa using hs 1
    refine ⟨trans_ne _ _ (trans_ne _ _ hl' hm') hr',?_⟩
    rw [variation_trans _ _ (trans_ne _ _ hl' hm') hr',variation_trans _ _ hl' hm',
      variation_slit ht.left l.continuous sl,variation_slit ht.left m.continuous sm,
      variation_slit ht.middle r.continuous sr]
    simp only [Path.source,Path.target]
    linarith [(ht.sector hv).cocycle]
  | @split c w d x v y γ η f _ _ hl hr =>
    have ht : Triangle (p.z c) (p.z w) (p.z d) := face_triangle g p (p.radius_pos g.hn) f
    refine ⟨trans_ne _ _ hl.1 hr.1,?_⟩
    rw [variation_trans _ _ hl.1 hr.1,hl.2,hr.2]
    linarith [ht.cocycle]

theorem complete (g : Tiled t a b) (f : FaceAt t a b c d d)
    {γ : Path (p.z c) (p.z d)} (h : p.Walk t c d γ) :
    (∀ u, γ u ≠ 0) ∧ variation γ = (p.z d/p.z c).arg ∧ |variation γ| < π := by
  have ht : Triangle (p.z c) (p.z d) (p.z d) := face_triangle g p (p.radius_pos g.hn) f
  obtain ⟨hne,eq⟩ := p.along g h
  simp [div_self ht.left,div_self ht.middle] at eq
  exact ⟨hne,eq,eq.symm ▸ ht.arg_short⟩

end Poles
end CFMPA.Quant.Axis
