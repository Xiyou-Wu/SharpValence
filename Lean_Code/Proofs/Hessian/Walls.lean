import Lean_Code.Proofs.Local.WordSpace
import Lean_Code.Proofs.Quant.Dihedral
import Lean_Code.Foundations.Descent.WallSeparation

/-! Compact word shapes exclude tangent ideal wall pairs. A null sum of
two distinct normals would give points on the first plane arbitrarily
near the second. A tile meeting the first plane must then contain both
labels, contradicting strict separation within that tile. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMPA.Family
open Real

variable {I : Type} {n : I → V4}

private theorem expand_tile (t : Tile n) (x : Vec) (v : V4) :
    lorentz (t.F x) v = ∑ i, x i * lorentz (n (t.label i)) v := by
  let f : V4 →ₗ[ℝ] ℝ := {
    toFun := fun u => lorentz u v
    map_add' := fun _ _ => lorentz_add _ _ _
    map_smul' := fun _ _ => lorentz_scale _ _ _ }
  have eq : x = ∑ i, x i • (Pi.single i (1:ℝ) : Vec) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  change f (t.F x) = _
  conv_lhs => rw [eq,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,t.col]
  rfl

private theorem remote (t : Tile n) (hn : WallNormals n) {c : ℝ} (hb : BoundedShape t.A c)
    (x : Piece t.A) (i : I) (ne : ∀ j, t.label j ≠ i) :
    lorentz (t.point hn x).val (n i) ≤ -1/8 := by
  have he : -32 ≤ form t.A x.val x.val := by
    calc _ = ∑ j, x.val j * (-32) := by rw [← Finset.sum_mul,x.property.total]; norm_num
         _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
           (by linarith [(row_bounds hb x.property j).1,x.property.nonneg j]) (x.property.nonneg j)
  let r := √(-form t.A x.val x.val)
  have hr : 0 < r := sqrt_pos.2 (neg_pos.mpr (timelike x.property))
  have hl : r ≤ 8 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  change lorentz (t.F (r⁻¹ • x.val)) (n i) ≤ _
  rw [map_smul,lorentz_scale,expand_tile]
  have hu : (∑ j, x.val j * lorentz (n (t.label j)) (n i)) ≤ -1 := by
    calc _ ≤ ∑ j, x.val j * (-1) := Finset.sum_le_sum fun j _ =>
             mul_le_mul_of_nonneg_left (hn.2 _ _ (ne j)).1 (x.property.nonneg j)
         _ = _ := by rw [← Finset.sum_mul,x.property.total,one_mul]
  apply (mul_le_mul_of_nonneg_left hu (inv_pos.mpr hr).le).trans
  field_simp
  linarith

private theorem near_wall (hn : WallNormals n) (i j : I) (hij : i ≠ j)
    (he : lorentz (n i) (n j) = -1) :
    ∃ y ∈ plane (n i), -1/8 < lorentz y.val (n j) := by
  obtain ⟨x,hx⟩ := plane_point (hn.1 i)
  have hs := hn.strict hij hx
  change lorentz x.val (n i) = 0 at hx
  let d := -lorentz x.val (n j)
  have hd : 0 < d := neg_pos.mpr hs
  let u := n i + n j
  have ht : 0 < u 0 := (hn.2 i j hij).2
  have hu : lorentz u (n i) = 0 := by
    rw [show u = n i+n j from rfl,lorentz_add,lorentz_swap (n j),hn.1,he]; norm_num
  have hv : lorentz u (n j) = 0 := by
    rw [show u = n i+n j from rfl,lorentz_add,he,hn.1]; norm_num
  have hh : lorentz u u = 0 := by
    change lorentz (n i+n j) u = 0
    rw [lorentz_add,lorentz_swap (n i),lorentz_swap (n j),hu,hv,add_zero]
  have hux : lorentz u x.val = -d := by
    rw [show u = n i+n j from rfl,lorentz_add,lorentz_swap (n i),lorentz_swap (n j),hx,zero_add]
    simp [d]
  let v := x.val + (32*d) • u
  have hn' : 0 < v 0 := add_pos x.property.2 (mul_pos (by positivity) ht)
  have hvi : lorentz v (n i) = 0 := by unfold v; rw [lorentz_add,lorentz_scale,hu,hx]; ring
  have hvj : lorentz v (n j) = -d := by
    unfold v d
    rw [lorentz_add,lorentz_scale,hv]; ring
  have huv : lorentz u v = -d := by
    rw [lorentz_swap,show v = x.val+(32*d) • u from rfl,lorentz_add,lorentz_scale,hh,
      lorentz_swap x.val u,hux]; ring
  have hxv : lorentz x.val v = -1-32*d^2 := by
    rw [lorentz_swap,show v = x.val+(32*d) • u from rfl,lorentz_add,lorentz_scale,
      x.property.1,hux]; ring
  have hvv : lorentz v v = -(1+64*d^2) := by
    change lorentz (x.val + (32*d) • u) v = _
    rw [lorentz_add,lorentz_scale,huv,hxv]; ring
  let r := √(1+64*d^2)
  have hr : 0 < r := by unfold r; positivity
  have hl : 8*d < r := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hy : lorentz (r⁻¹ • v) (r⁻¹ • v) = -1 := by
    rw [lorentz_scale,lorentz_swap v _,lorentz_scale,hvv]
    have eq : 1+64*d^2 = r^2 := (Real.sq_sqrt (by positivity)).symm
    rw [eq]
    field_simp
  let y : H := ⟨r⁻¹ • v,hy,mul_pos (inv_pos.2 hr) hn'⟩
  refine ⟨y,?_,?_⟩
  · change lorentz (r⁻¹ • v) (n i) = 0
    rw [lorentz_scale,hvi,mul_zero]
  · change -1/8 < lorentz (r⁻¹ • v) (n j)
    rw [lorentz_scale,hvj]
    field_simp
    linarith

variable {m : ℕ} [NeZero m] {w : Family.Word m}

private theorem shapes (hm : 2 ≤ m) (M : WordSpace w) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, BoundedShape (M.A t) c := by
  have hu := (Quant.geometry_cap (pairing w) (Family.noReturn w) (seven w hm) M.geo).1
  let a := fun e => cosh (M.L e) - 1
  let c := min (a (ofBool w false)) (a (ofBool w true))
  have hp (e) : 0 < a e := sub_pos.mpr (M.h e)
  have hl (e) : c ≤ a e := by
    obtain ⟨b,rfl⟩ := (twoEdges w).symm.surjective e
    change c ≤ a (ofBool w b)
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨c,lt_min (hp _) (hp _),?_⟩
  intro t i j h
  let e := (edgeMap (pairing w)).read t i j
  have hg : (M.A t).g i j = -cosh (M.L e) := by simp [WordSpace.A,gramOf,h,e]
  rw [hg]
  have h1 := hl e
  unfold a at h1
  exact ⟨(neg_le_neg (Gram.cosh_upper (M.geo.1 e).le (hu e)).le),by linarith⟩

theorem wall_bounds (hn : 2 ≤ m) (M : WordSpace w) (S : Model M.c M.d) :
    NullAtInfinity (wallRegion S.n) ∧ ∀ i j, i ≠ j → lorentz (S.n i) (S.n j) < -1 := by
  obtain ⟨c,hc,h⟩ := shapes hn M
  have hb (k) : BoundedShape (S.t k).A c := by rw [S.eq]; exact h _
  constructor
  · apply null_of_blocks (wall_convex S.n) S.hn.1 (fun i j he => (S.hn.2 i j he).1) hc
    intro x hx
    obtain ⟨k,y,rfl⟩ := S.decomp.cover x hx
    exact ⟨_,y,(S.t k).F,(S.t k).label,hb k,(S.t k).gram,(S.t k).col,rfl⟩
  intro i j he
  refine lt_of_le_of_ne (S.hn.2 i j he).1 ?_
  intro eq
  obtain ⟨y,hy,hy'⟩ := near_wall S.hn i j he eq
  obtain ⟨k,x,rfl⟩ := S.decomp.cover y (S.hn.boundary.2 i hy)
  obtain ⟨a,ha,_⟩ := ((S.t k).mem_plane S.hn x i).mp hy
  apply hy'.not_ge (remote _ S.hn (hb k) x j ?_)
  intro b hbj
  have hab : a ≠ b := fun h => he (ha.symm.trans ((congrArg _ h).trans hbj))
  rw [← ha,← hbj,(S.t k).product] at eq
  exact ((S.t k).A.off _ _ hab).ne eq

end CFMPA.Kojima
