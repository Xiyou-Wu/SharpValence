import Lean_Code.Foundations.Winding.CutSum

/-! A cut across a boundary axis telescopes. The direction of a crossing
is read from the determinant of the supporting face at the first corner. -/
noncomputable section
namespace CFMP7.Winding.Cut
open Ball Spec Sweep Equiv
open scoped Classical
variable {V : Type} {D : Ball.Complex V} {u v a b x y : V} {p : V → V3} {h : V → ℝ}

def det (p : V → V3) (u v x y : V) := A p ![u,v,x,y]

theorem det_skew (p : V → V3) (u v x y : V) :
    det p u v y x = -det p u v x y := by
  have hh := signed_det p ![u,v,x,y] (swap 2 3)
  rw [Perm.sign_swap (by decide)] at hh
  simpa using hh

theorem det_flip (p : V → V3) (u v x y : V) :
    det p u x v y = -det p u v x y := by
  have hh := signed_det p ![u,v,x,y] (swap 1 2)
  rw [Perm.sign_swap (by decide)] at hh
  simpa using hh

theorem det_same (p : V → V3) (u v x : V) : det p u v x x = 0 := by
  linarith only [det_skew p u v x x]

theorem det_outer (hp : Representative D p) (ho : outer D u v a)
    (ht : ∃ t ∈ D.blocks, oriented t u v a) (xu : x ≠ u) (xv : x ≠ v) (xa : x ≠ a) :
    0 < det p u v a x := by
  obtain ⟨t,ht,ot⟩ := ht
  let s : Tet V := ![u,v,a,x]
  let M := Matrix.of fun i => Ball.lift (p (s i))
  let r (i) := (Real.sqrt (dot (p (s i)) (p (s i)) - 1))⁻¹
  have hr (i) : 0 < r i := inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  have he : rows p s = Matrix.of (fun i j => r i * M i j) := by
    ext i j
    simp [rows,normal,r,M,div_eq_mul_inv,mul_comm]
  have hm : 0 < M.det := by
    have e : M = Matrix.of ![Ball.lift (p u),Ball.lift (p v),Ball.lift (p a),Ball.lift (p x)] := by
      ext i j
      fin_cases i <;> rfl
    rw [e]
    exact (hp.2.2 _ ht _ _ _ ot ho).2 _ xu xv xa
  change 0 < A p s
  rw [← rows_det,he,Matrix.det_mul_column]
  exact mul_pos (Finset.prod_pos (fun i _ => hr i)) hm

theorem cramer (F : V4 →ₗ[ℝ] ℝ)
    (hu : F (normal (p u)) = 0) (hv : F (normal (p v)) = 0)
    (hy : 0 < det p u v a y) (x : V) :
    det p u v a y * F (normal (p x)) - det p u v a x * F (normal (p y)) =
      det p u v x y * F (normal (p a)) := by
  let t : Tet V := ![u,v,a,y]
  have ht : 0 < A p t := hy
  let r := bary p t (normal (p x))
  have ev (L : V4 →ₗ[ℝ] ℝ) (h1 : L (normal (p u)) = 0) (h2 : L (normal (p v)) = 0) :
      L (normal (p x)) = r 2 * L (normal (p a)) + r 3 * L (normal (p y)) := by
    have ee := congrArg L (reconstruct_perm ht (normal (p x)) (Equiv.refl _))
    simp only [Equiv.refl_apply,map_add,map_smul,smul_eq_mul] at ee
    change L _ = r 0 * L (normal (p u)) + (r 1 * L (normal (p v)) + _) at ee
    rw [h1,h2,mul_zero,mul_zero,zero_add,zero_add] at ee
    exact ee
  have en (w : V) : det p u v w x = r 2 * det p u v w a + r 3 * det p u v w y := by
    apply ev (lastRow (normal (p u)) (normal (p v)) (normal (p w)))
    · exact Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 3) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 3) (by decide) rfl
  rw [ev F hu hv, en a, det_skew p u v y x,en y,
    det_skew p u v a y,det_same,det_same]
  ring

def score (f : Flag p u h) (v : V) := f.J - h v • f.L

theorem Flag.score_val (f : Flag p u h) (hx : x ≠ u) :
    score f v (normal (p x)) = (h x - h v) * f.L (normal (p x)) := by
  simp [score,f.coord x hx,sub_mul]

def step (h : V → ℝ) (v a x : V) : ℝ := if 0 < (h a - h v)*(h x - h v) then 1 else 0

def First (p : V → V3) (u v a : V) :=
  ∀ x, x ≠ u → x ≠ v → x ≠ a → 0 < det p u v a x

theorem Flag.cross_positive (f : Flag p u h) (vu : v ≠ u) (au : a ≠ u) (ha : First p u v a)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (hx : 0 < (h a - h v)*(h x - h v)) (hy : (h a - h v)*(h y - h v) < 0) :
    0 < det p u v x y := by
  let F := score f v
  have hu : F (normal (p u)) = 0 := by simp [F,score,f.zeroL,f.zeroJ]
  have hv : F (normal (p v)) = 0 := by rw [show F = _ from rfl, f.score_val vu]; ring
  have hd : 0 < det p u v a y :=
    ha y yu yv (fun he => (mul_self_nonneg _).not_gt (he ▸ hy))
  have hd' : 0 ≤ det p u v a x := by
    by_cases he : x = a
    · rw [he,det_same]
    exact (ha x xu xv he).le
  have hs : 0 < F (normal (p a))*F (normal (p x)) := by
    unfold F
    rw [f.score_val au,f.score_val xu,mul_mul_mul_comm]
    exact mul_pos hx (mul_pos (f.pos _ au) (f.pos _ xu))
  have hs' : F (normal (p a))*F (normal (p y)) < 0 := by
    unfold F
    rw [f.score_val au,f.score_val yu,mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos hy (mul_pos (f.pos _ au) (f.pos _ yu))
  have he := cramer F hu hv hd x
  apply pos_of_mul_pos_left (b := F (normal (p a))^2) _ (sq_nonneg _)
  have he' : det p u v x y * F (normal (p a))^2 =
      det p u v a y * (F (normal (p a)) * F (normal (p x))) -
        det p u v a x * (F (normal (p a)) * F (normal (p y))) := by
    linear_combination -F (normal (p a)) * he
  rw [he']
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hd' hs'.le).trans_lt (mul_pos hd hs))

theorem Flag.cut_step (f : Flag p u h) (vu : v ≠ u) (au : a ≠ u) (av : a ≠ v)
    (ha : First p u v a) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    cut p h u v x y = step h v a x - step h v a y := by
  have hn (z) (zu : z ≠ u) (zv : z ≠ v) : h z - h v ≠ 0 :=
    sub_ne_zero.mpr (fun e => zv (f.inj zu vu e))
  have na := hn a au av
  have nx := mul_ne_zero na (hn x xu xv)
  have ny := mul_ne_zero na (hn y yu yv)
  have he : ((h a-h v)*(h x-h v))*((h a-h v)*(h y-h v)) =
      (h a-h v)^2 * ((h x-h v)*(h y-h v)) := by ring
  have ep := sq_pos_of_ne_zero na
  have hc {i j : V} (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v)
      (hi : 0 < (h a-h v)*(h i-h v)) (hj : (h a-h v)*(h j-h v) < 0) :
      cut p h u v i j = 1 := by
    have hl : (h i-h v)*(h j-h v) < 0 := by
      apply neg_of_mul_neg_right _ ep.le
      convert mul_neg_of_pos_of_neg hi hj using 1
      ring
    have hpos : 0 < A p ![u,v,i,j] := f.cross_positive vu au ha iu iv ju jv hi hj
    rw [cut,if_pos hl,index,if_pos hpos]
  unfold step
  rcases lt_or_gt_of_ne nx with hx|hx <;> rcases lt_or_gt_of_ne ny with hy|hy
  · have hh := mul_pos_of_neg_of_neg hx hy
    rw [he] at hh
    simp [cut,(pos_of_mul_pos_right hh ep.le).not_gt,hx.not_gt,hy.not_gt]
  · rw [cut_skew,hc yu yv xu xv hy hx,if_neg hx.not_gt,if_pos hy,zero_sub]
  · rw [hc xu xv yu yv hx hy,if_pos hx,if_neg hy.not_gt,sub_zero]
  · have hh := mul_pos hx hy
    rw [he] at hh
    simp [cut,(pos_of_mul_pos_right hh ep.le).not_gt,hx,hy]

def Last (p : V → V3) (u v b : V) :=
  ∀ x, x ≠ u → x ≠ v → x ≠ b → det p u v b x < 0

theorem First.unique (h : First p u v a) (k : First p u v b)
    (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) : a = b := by
  by_contra hn
  have he := h b bu bv (Ne.symm hn)
  rw [det_skew] at he
  linarith [k a au av hn]

theorem Last.unique (h : Last p u v a) (k : Last p u v b)
    (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) : a = b := by
  by_contra hn
  have he := h b bu bv (Ne.symm hn)
  rw [det_skew] at he
  linarith [k a au av hn]

variable [Fintype V]
open StarBlock Finset

theorem missing_plus (hq : Qualified D) (hp : Representative D p) (n : u ≠ v)
    (b : ↥(link D u v)) (hn : ∀ t : StarBlock D u v, plus n t ≠ b) : Last p u v b.val := by
  have hb := outer_missing hq n b (Or.inl hn)
  obtain ⟨t,ht⟩ := occurs n b
  have ho : oriented t.val u b.val v := by
    rw [← ht.resolve_left (hn t)]
    exact t.neg n
  have he : outer D u b.val v := by
    unfold outer face contains at hb ⊢
    simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hb ⊢
    exact hb
  intro x xu xv xb
  have h := det_outer hp he ⟨_,t.mem,ho⟩ xu xb xv
  rw [det_flip] at h
  exact neg_pos.mp h

theorem missing_minus (hq : Qualified D) (hp : Representative D p) (n : u ≠ v)
    (a : ↥(link D u v)) (hn : ∀ t : StarBlock D u v, minus n t ≠ a) : First p u v a.val := by
  have ha := outer_missing hq n a (Or.inr hn)
  obtain ⟨t,ht⟩ := occurs n a
  have ho : oriented t.val u v a.val := by
    rw [← ht.resolve_right (hn t)]
    exact t.pos n
  exact fun _ xu xv xa => det_outer hp ha ⟨_,t.mem,ho⟩ xu xv xa

private theorem omit_one {X Y : Type} [Fintype X] [Fintype Y]
    (h : Fintype.card X < Fintype.card Y) (g : X → Y) (hi : Function.Injective g)
    (P : Y → Prop) (hp : ∀ y, (∀ x, g x ≠ y) → P y)
    (hu : ∀ x y, P x → P y → x = y) (f : Y → ℝ) :
    ∃ b, P b ∧ (∑ x, f (g x)) = (∑ y, f y) - f b := by
  have ex : ∃ b, ∀ x, g x ≠ b := by
    by_contra! h'
    exact h.not_ge (Fintype.card_le_of_surjective g h')
  obtain ⟨b,hb⟩ := ex
  have he : univ.image g = univ.erase b := by
    ext y
    simp only [mem_image,mem_univ,true_and,mem_erase,and_true]
    constructor
    · rintro ⟨x,rfl⟩
      exact hb x
    · intro hy
      by_contra! h'
      exact hy (hu y b (hp _ h') (hp _ hb))
  exact ⟨b,hp _ hb,by rw [← sum_image hi.injOn,he,sum_erase_eq_sub (mem_univ b)]⟩

theorem Flag.rim_sum (f : Flag p u h) (hq : Qualified D) (hp : Representative D p)
    (hr : rim D u v) (n : u ≠ v) :
    ∃ a b : ↥(link D u v), First p u v a.val ∧ Last p u v b.val ∧
      (∑ t : StarBlock D u v, cut p h u v (plus n t).val (minus n t).val) =
        1 - step h v a.val b.val := by
  have lt : Fintype.card (StarBlock D u v) < Fintype.card ↥(link D u v) := by
    simpa only [StarBlock,Fintype.card_coe] using valence_lt_link hq hr
  have l (x : ↥(link D u v)) : x.val ≠ u := (mem_link.mp x.property).2.1.symm
  have r (x : ↥(link D u v)) : x.val ≠ v := (mem_link.mp x.property).2.2.1.symm
  obtain ⟨a,ha,_⟩ := omit_one lt (minus n) (minus_inj hq n)
    (fun x => First p u v x.val) (missing_minus hq hp n)
    (fun i j hi hj => Subtype.ext (hi.unique hj (l i) (r i) (l j) (r j))) (fun _ => 0)
  let g (x : ↥(link D u v)) := step h v a.val x.val
  obtain ⟨b,hb,hs⟩ := omit_one lt (plus n) (plus_inj hq n)
    (fun x => Last p u v x.val) (missing_plus hq hp n)
    (fun i j hi hj => Subtype.ext (hi.unique hj (l i) (r i) (l j) (r j))) g
  obtain ⟨a',ha',hs'⟩ := omit_one lt (minus n) (minus_inj hq n)
    (fun x => First p u v x.val) (missing_minus hq hp n)
    (fun i j hi hj => Subtype.ext (hi.unique hj (l i) (r i) (l j) (r j))) g
  have h1 : g a' = 1 := by
    have e : a' = a := Subtype.ext (ha'.unique ha (l _) (r _) (l _) (r _))
    have hn : h a.val - h v ≠ 0 :=
      sub_ne_zero.mpr fun he => r a (f.inj (l a) n.symm he)
    rw [e]
    exact if_pos (mul_self_pos.mpr hn)
  refine ⟨a,b,ha,hb,?_⟩
  have hc (t : StarBlock D u v) :
      cut p h u v (plus n t).val (minus n t).val = g (plus n t) - g (minus n t) :=
    f.cut_step n.symm (l a) (r a) ha (l _) (r _) (l _) (r _)
  simp_rw [hc]
  rw [sum_sub_distrib,hs,hs',h1]
  unfold g
  ring

theorem Flag.rim_nonneg (f : Flag p u h) (hq : Qualified D) (hp : Representative D p)
    (e : ↥(neighbors D u)) (hr : rim D u e.val) : 0 ≤ row p h e := by
  obtain ⟨a,b,ha,hb,hs⟩ := f.rim_sum hq hp hr (ne e)
  rw [row,hs,step]
  split <;> norm_num

omit [Fintype V] in
private theorem no_same (f : Flag p u h) (vu : v ≠ u) (au : a ≠ u) (bu : b ≠ u) (bv : b ≠ v)
    (ha : First p u v a) (hb : Last p u v b) (xu : x ≠ u)
    (hx : (h a - h v)*(h x - h v) < 0) : step h v a b = 0 := by
  unfold step
  apply if_neg
  intro hi
  have xv : x ≠ v := by rintro rfl; simp at hx
  have xb : x ≠ b := by rintro rfl; exact hi.not_ge hx.le
  have hpos := f.cross_positive vu au ha bu bv xu xv hi hx
  exact hpos.not_ge (hb _ xu xv xb).le

theorem Flag.rim_one (f : Flag p u h) (hq : Qualified D) (hp : Representative D p)
    (e : ↥(neighbors D u)) (hr : rim D u e.val)
    (lo : ∃ w : ↥(neighbors D u), h w.val < h e.val)
    (hi : ∃ w : ↥(neighbors D u), h e.val < h w.val) : row p h e = 1 := by
  obtain ⟨a,b,ha,hb,hs⟩ := f.rim_sum hq hp hr (ne e)
  have au := (mem_link.mp a.property).2.1.symm
  have av := (mem_link.mp a.property).2.2.1.symm
  have bu := (mem_link.mp b.property).2.1.symm
  have bv := (mem_link.mp b.property).2.2.1.symm
  have nae : h a.val ≠ h e.val := fun he => av (f.inj au (ne e).symm he)
  rw [row,hs,sub_eq_self]
  rcases lt_or_gt_of_ne nae with hh | hh
  · obtain ⟨w,hw⟩ := hi
    exact no_same f (ne e).symm au bu bv ha hb (ne w).symm
      (mul_neg_of_neg_of_pos (sub_neg.mpr hh) (sub_pos.mpr hw))
  · obtain ⟨w,hw⟩ := lo
    exact no_same f (ne e).symm au bu bv ha hb (ne w).symm
      (mul_neg_of_pos_of_neg (sub_pos.mpr hh) (sub_neg.mpr hw))

end CFMP7.Winding.Cut
