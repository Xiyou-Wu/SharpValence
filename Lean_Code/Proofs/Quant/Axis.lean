import Lean_Code.Proofs.Sharp.Branch
import Lean_Code.Proofs.Quant.Cone
import Lean_Code.Foundations.Geometry.Concentric
import Lean_Code.Foundations.Geometry.Short

/-! No pole on an off-axis triangular detour in the marked development.
All coefficients are nonnegative, so this applies to the whole triangle,
its truncation, its edges and its vertices. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Ball CFMP7.Winding
open scoped Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b : W}

structure Poles (n : W → V4) (a b : W) where
  M : Mat4
  det : M.det = 1
  iso : ∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y
  aligned : Aligned (M.mulVec (n a)) (M.mulVec (n b))
  apart : 1 < -lorentz (n a) (n b)
  time : 0 < M.mulVec (n a) 0

theorem poles_exist (hn : WallNormals n) (hab : a ≠ b)
    (h : 1 < -lorentz (n a) (n b)) : Nonempty (Poles n a b) := by
  obtain ⟨M,hd,hi,ha,ht⟩ := Sharp.axial_frame (hn.1 _) (hn.1 _) h (hn.2 _ _ hab).2
  exact ⟨M,hd,hi,ha,h,ht⟩

namespace Poles
variable (p : Poles n a b)
def vec (i : W) := p.M.mulVec (n i)
def ray (i : W) := rayOf (p.vec i)

theorem axis_span {z : V4} (eq : rayOf (p.M.mulVec z) = 0)
    (ha : lorentz z (n a) < 0) (hb : lorentz z (n b) < 0) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ z = u • n a + v • n b := by
  let x := p.vec a
  let y := p.vec b
  let w := p.M.mulVec z
  have hh : Aligned x y := p.aligned
  obtain ⟨hx,hy,⟨a1,a2,b1,b2⟩,⟨h0,h1⟩,he⟩ := hh
  have hf : 1 < -lorentz x y := by unfold x y vec; rw [p.iso]; exact p.apart
  simp [lorentz,a1,a2,b1,b2,← he] at hx hy hf
  have he3 : y 3 = -x 3 := by nlinarith only [hx,hy,h0,h1]
  have ne : x 0 ≠ 0 := by
    intro hz
    rw [hz] at hx hf
    rw [he3] at hf
    linarith only [hx,hf]
  have hz1 : w 1 = 0 := congrArg Complex.re eq
  have hz2 : w 2 = 0 := congrArg Complex.im eq
  let u := (w 0/x 0+w 3/x 3)/2
  let v := (w 0/x 0-w 3/x 3)/2
  have hz : z = u • n a + v • n b := by
    have inj : Function.Injective p.M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (p.det.symm ▸ isUnit_one))
    apply inj
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    change w = u • x + v • y
    funext j
    fin_cases j <;> simp [u,v,a1,a2,b1,b2,hz1,hz2,← he,he3]
    all_goals field_simp; ring
  have hna := p.aligned.hu
  have hnb := p.aligned.hv
  rw [p.iso] at hna hnb
  rw [hz,lorentz_add,lorentz_scale,lorentz_scale,hna,lorentz_swap (n b) (n a)] at ha
  rw [hz,lorentz_add,lorentz_scale,lorentz_scale,hnb] at hb
  have ht := p.apart
  refine ⟨u,v,?_,?_,hz⟩
  · by_contra! h
    linarith only [ha,hb,h,ht,mul_neg_of_pos_of_neg (show 0 < -lorentz (n a) (n b) by linarith) hb,
      mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ lorentz (n a) (n b)^2-1 by nlinarith)]
  by_contra! h
  linarith only [ha,hb,h,ht,mul_neg_of_pos_of_neg (show 0 < -lorentz (n a) (n b) by linarith) ha,
    mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ lorentz (n a) (n b)^2-1 by nlinarith)]

end Poles

def Off (a b c : W) := c ≠ a ∧ c ≠ b

def FaceAt (t : J → Tile n) (a b c d e : W) :=
  Off a b c ∧ Off a b d ∧ Off a b e ∧ ∃ k, c ∈ Set.range (t k).label ∧
    d ∈ Set.range (t k).label ∧ e ∈ Set.range (t k).label

structure Tiled (t : J → Tile n) (a b : W) : Prop where
  hn : WallNormals n
  ha : ∀ j, Ordinary (t j).A
  sep : SeparateTiles t
  ac : Across t ha
  lf : LocallyFinite (fun j => Set.range ((t j).point hn))
  hab : a ≠ b
  ne : (star t a b).Nonempty

theorem no_pole (g : Tiled t a b) (p : Poles n a b) {c d e : W} (f : FaceAt t a b c d e)
    {r s q : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hq : 0 ≤ q) (h : 0 < r+s+q) :
    (r:ℂ)*p.ray c + (s:ℂ)*p.ray d + (q:ℂ)*p.ray e ≠ 0 := by
  intro zero
  let z := r • n c + s • n d + q • n e
  have eq : rayOf (p.M.mulVec z) = 0 := by
    rw [← zero]
    simp only [z,Matrix.mulVec_add,Matrix.mulVec_smul,Poles.ray,Poles.vec]
    apply Complex.ext <;> simp [rayOf]
  obtain ⟨hc,hd,he,k,⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩ := f
  have ht (x : W) (h1 : c ≠ x) (h2 : d ≠ x) (h3 : e ≠ x) : lorentz z (n x) < 0 := by
    simp only [z,lorentz_add,lorentz_scale]
    linarith only [h,mul_le_mul_of_nonneg_left (g.hn.2 _ _ h1).1 hr,
      mul_le_mul_of_nonneg_left (g.hn.2 _ _ h2).1 hs,
      mul_le_mul_of_nonneg_left (g.hn.2 _ _ h3).1 hq]
  obtain ⟨u,v,hu,hv,heq⟩ := p.axis_span eq (ht _ hc.1 hd.1 he.1) (ht _ hc.2 hd.2 he.2)
  have read (m : Idx) : (t k).coord (g.ha k) z m =
      (if m = i then r else 0) + (if m = j then s else 0) + (if m = l then q else 0) := by
    unfold z
    rw [map_add,map_smul,← hl,Tile.coord_col,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      axis_coordinates g.ha hi hj]
    simp [Pi.single_apply,mul_ite]
  have mem : k ∈ star t a b := by
    apply in_star g.hn g.ha g.sep g.ac g.lf g.hab g.ne hu hv
    intro m
    rw [← heq,read]
    split_ifs <;> positivity
  obtain ⟨⟨m,hm⟩,⟨o,ho⟩⟩ := mem
  have hm1 : m ≠ i := fun h => hc.1 (hi.symm.trans (h ▸ hm))
  have hm2 : m ≠ j := fun h => hd.1 (hj.symm.trans (h ▸ hm))
  have hm3 : m ≠ l := fun h => he.1 (hl.symm.trans (h ▸ hm))
  have bad := read m
  rw [heq,axis_coordinates g.ha hm ho,if_pos rfl,if_neg hm1,if_neg hm2,if_neg hm3] at bad
  split_ifs at bad <;> linarith

end CFMPA.Quant.Axis
