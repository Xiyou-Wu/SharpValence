import Lean_Code.Foundations.Winding.Cut
import Lean_Code.Foundations.Winding.Bary

/-! A flag determines a line in each axial plane. Its signed crossing
depends only on the two heights and the oriented volume. -/
namespace CFMP7.Winding.Cut
open Ball Spec
open scoped Classical
noncomputable section

variable {V : Type} {p : V → V3} {u v : V} {M : Mat4}

def cut (p : V → V3) (h : V → ℝ) (u v a b : V) :=
  if (h a - h v)*(h b - h v) < 0 then index (A p ![u,v,a,b]) else 0

def height (p : V → V3) (u : V) (w : V4) := w 0 - normal (p u) 0 * lorentz (normal (p u)) w

def weight (p : V → V3) (u : V) : V4 →ₗ[ℝ] ℝ where
  toFun := height p u
  map_add' x y := by simp [height,lorentz]; ring
  map_smul' c w := by simp [height,lorentz]; ring

structure Flag (p : V → V3) (u : V) (h : V → ℝ) where
  L : V4 →ₗ[ℝ] ℝ
  J : V4 →ₗ[ℝ] ℝ
  zeroL : L (normal (p u)) = 0
  zeroJ : J (normal (p u)) = 0
  pos : ∀ i, i ≠ u → 0 < L (normal (p i))
  coord : ∀ i, i ≠ u → J (normal (p i)) = h i * L (normal (p i))
  inj : Set.InjOn h {i | i ≠ u}

variable {h : V → ℝ} {a b : V}

theorem det_axis (ha : Axial p u v M) (a b : V) :
    A p ![u,v,a,b] =
      (2 * M.mulVec (normal (p u)) 0 * M.mulVec (normal (p u)) 3) *
        clockwiseArea (rays M p a) (rays M p b) := by
  let n (i : V) := M.mulVec (normal (p i))
  have hd : det4 (n u) (n v) (n a) (n b) = A p ![u,v,a,b] := by
    unfold n
    rw [det4_mulVec,ha.det,mul_one]
    rfl
  have al : Aligned (n u) (n v) := ha.align
  obtain ⟨h0,h1,⟨a1,a2,b1,b2⟩,⟨h3,h4⟩,e⟩ := al
  simp [lorentz,a1,a2,b1,b2,← e] at h0 h1
  have he : n v 3 = -n u 3 := by nlinarith only [h0,h1,h3,h4]
  have uu : n u = ![n u 0,0,0,n u 3] := by
    funext j
    fin_cases j <;> simp [a1,a2]
  have vv : n v = ![n u 0,0,0,-n u 3] := by
    funext j
    fin_cases j <;> simp [b1,b2,he,e]
  rw [← hd,uu,vv,axis_det]
  simp only [clockwiseArea,rays,rayOf,n]
  ring

theorem index_axis (ha : Axial p u v M) (a b : V) :
    index (A p ![u,v,a,b]) = index (clockwiseArea (rays M p a) (rays M p b)) := by
  rw [det_axis ha, index_mul (mul_pos (mul_pos (by norm_num) ha.time) ha.align.opp.1)]

private theorem transverse_exact {x y : V4} (ha : Aligned x y) (hs : 0 < x 0)
    (F : V4 →ₗ[ℝ] ℝ) (hx : F x = 0) (hy : F y = 0) (w : V4) :
    (-transverse F).re * (rayOf w).re + (-transverse F).im * (rayOf w).im = F w := by
  obtain ⟨h0,hv,⟨a,b,c,d⟩,⟨ht,ht'⟩,e⟩ := ha
  simp [lorentz,a,b,c,d,← e] at h0 hv
  have he : y 3 = -x 3 := by nlinarith only [h0,hv,ht,ht']
  let r := w 0/(2*x 0) + w 3/(2*x 3)
  let s := w 0/(2*x 0) - w 3/(2*x 3)
  have heq : w = r • x + s • y +
      (w 1 • (![0,1,0,0] : V4) + w 2 • (![0,0,1,0] : V4)) := by
    funext j
    fin_cases j <;> simp [a,b,c,d,← e,he,r,s] <;> field_simp <;> ring
  have hh := congrArg F heq
  simp only [map_add,map_smul,hx,hy,smul_eq_mul] at hh
  simp only [transverse,rayOf,Complex.neg_re,Complex.neg_im]
  linarith only [hh]

theorem Flag.line (f : Flag p u h) (hne : v ≠ u) {x y : V} (ha : Axial p x y M)
    (ho : (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    ∃ z : ℂ, ∀ i, i ≠ u → i ≠ v →
      ∃ c : ℝ, 0 < c ∧ side z (M.mulVec (normal (p i))) = c * (h i - h v) := by
  let F := (f.J - h v • f.L).comp (M⁻¹).mulVecLin
  have he (i) : F (M.mulVec (normal (p i))) =
      f.J (normal (p i)) - h v * f.L (normal (p i)) := by
    change (f.J - h v • f.L) ((M⁻¹).mulVec (M.mulVec (normal (p i)))) = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [ha.det]; exact isUnit_one),
      Matrix.one_mulVec]
    rfl
  have hu : F (M.mulVec (normal (p u))) = 0 := by rw [he,f.zeroJ,f.zeroL]; ring
  have hv : F (M.mulVec (normal (p v))) = 0 := by rw [he,f.coord _ hne]; ring
  refine ⟨-transverse F,?_⟩
  intro i h1 h2
  have hx : F (M.mulVec (normal (p x))) = 0 := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have hy : F (M.mulVec (normal (p y))) = 0 := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have eq := transverse_exact ha.align ha.time F hx hy (M.mulVec (normal (p i)))
  rw [he,f.coord _ h1,← sub_mul] at eq
  have hh : h i ≠ h v := fun e => h2 (f.inj h1 hne e)
  have hn : rayOf (M.mulVec (normal (p i))) ≠ 0 := by
    intro hz
    rw [hz] at eq
    exact (mul_ne_zero (sub_ne_zero.mpr hh) (f.pos _ h1).ne') (by simpa using eq.symm)
  refine ⟨_,div_pos (f.pos _ h1) (Complex.normSq_pos.mpr hn),?_⟩
  rw [side,Complex.div_re,← add_div,eq]; ring

theorem Flag.cut_eq (f : Flag p u h) (hne : v ≠ u) (ha : Axial p u v M) :
    let n := fun i => M.mulVec (normal (p i))
    ∃ z : ℂ, (∀ a, a ≠ u → a ≠ v → side z (n a) ≠ 0) ∧
      ∀ a b, a ≠ u → a ≠ v → b ≠ u → b ≠ v → cut p h u v a b = count z (n a) (n b) := by
  obtain ⟨z,hz⟩ := f.line hne ha (.inl ⟨rfl,rfl⟩)
  refine ⟨z,?_,?_⟩
  · intro a hu hv
    obtain ⟨c,hc,he⟩ := hz a hu hv
    rw [he]
    exact mul_ne_zero hc.ne' (sub_ne_zero.mpr (fun e => hv (f.inj hu hne e)))
  · intro a b au av bu bv
    obtain ⟨c,hc,he⟩ := hz a au av
    obtain ⟨d,hd,he'⟩ := hz b bu bv
    rw [cut,count,he,he',mul_mul_mul_comm c _ d,index_axis ha]
    have hn (r : ℝ) : c*d*r < 0 ↔ r < 0 :=
      ⟨fun h => neg_of_mul_neg_right h (mul_pos hc hd).le,mul_neg_of_pos_of_neg (mul_pos hc hd)⟩
    simp only [hn,rays]

theorem Flag.rev_cut_eq (f : Flag p u h) (hne : v ≠ u) (ha : Axial p v u M) :
    let n := fun i => M.mulVec (normal (p i))
    ∃ z : ℂ, (∀ a, a ≠ u → a ≠ v → side z (n a) ≠ 0) ∧
      ∀ a b, a ≠ u → a ≠ v → b ≠ u → b ≠ v → cut p h u v a b = -count z (n a) (n b) := by
  obtain ⟨z,hz⟩ := f.line hne ha (.inr ⟨rfl,rfl⟩)
  refine ⟨z,?_,?_⟩
  · intro a hu hv
    obtain ⟨c,hc,he⟩ := hz a hu hv
    rw [he]
    exact mul_ne_zero hc.ne' (sub_ne_zero.mpr (fun e => hv (f.inj hu hne e)))
  · intro a b au av bu bv
    obtain ⟨c,hc,he⟩ := hz a au av
    obtain ⟨d,hd,he'⟩ := hz b bu bv
    have swap : A p ![u,v,a,b] = -A p ![v,u,a,b] := by
      have hh := Sweep.signed_det p ![v,u,a,b] (Equiv.swap 0 1)
      rw [Equiv.Perm.sign_swap (by decide)] at hh
      simpa using hh
    rw [cut,count,he,he',mul_mul_mul_comm c _ d,swap,index_neg,index_axis ha]
    have hn (r : ℝ) : c*d*r < 0 ↔ r < 0 :=
      ⟨fun h => neg_of_mul_neg_right h (mul_pos hc hd).le,mul_neg_of_pos_of_neg (mul_pos hc hd)⟩
    simp only [hn,rays]; split <;> simp

theorem cut_skew (p : V → V3) (h : V → ℝ) (u v a b : V) :
    cut p h u v a b = -cut p h u v b a := by
  have he : A p ![u,v,b,a] = -A p ![u,v,a,b] := by
    have hh := Sweep.signed_det p ![u,v,a,b] (Equiv.swap 2 3)
    rw [Equiv.Perm.sign_swap (by decide)] at hh
    simpa using hh
  unfold cut
  rw [he,index_neg,mul_comm (h b-h v)]
  split <;> simp

end
end CFMP7.Winding.Cut

