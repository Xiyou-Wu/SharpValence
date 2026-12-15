import Lean_Code.Foundations.Winding.FlatCenters

/-! R2. A half-open ray index on planar triangles. The probe may land on
a vertex or edge. Only triangles strictly containing the probe are charged. -/
namespace CFMP7.Winding.Radii
open PlaneCircle
noncomputable section
open scoped Classical

variable {V : Type} {p : V → PlaneCircle} {f : PlaneCircle → ℝ} {a b c q : PlaneCircle}

def proj (s t : ℝ) (x : PlaneCircle) := s*x.x+t*x.y

def ray (f : PlaneCircle → ℝ) (q a b : PlaneCircle) : ℤ :=
  if f a ≤ f q ∧ f q < f b ∧ 0 < area a b q then 1
  else if f b ≤ f q ∧ f q < f a ∧ area a b q < 0 then -1 else 0

def index (f : PlaneCircle → ℝ) (q a b c : PlaneCircle) :=
  ray f q a b + ray f q b c + ray f q c a

def interior (q a b c : PlaneCircle) :=
  0 < area a b q ∧ 0 < area b c q ∧ 0 < area c a q

theorem area_reverse (a b c : PlaneCircle) : area b a c = -area a b c := by
  unfold area
  ring

theorem ray_reverse (f : PlaneCircle → ℝ) (q a b : PlaneCircle) :
    ray f q b a = -ray f q a b := by
  unfold ray
  rw [area_reverse a b q]
  split_ifs <;> grind

theorem index_cycle (f : PlaneCircle → ℝ) (q a b c : PlaneCircle) :
    index f q a b c = index f q b c a := by
  unfold index
  ring

theorem index_le (f : PlaneCircle → ℝ) (q a b c : PlaneCircle) :
    index f q a b c ≤ 1 := by
  unfold index ray
  split_ifs <;> grind

theorem index_zero (h : f q < f a) (k : f q < f b) (l : f q < f c) :
    index f q a b c = 0 := by
  simp [index,ray,h.not_ge,k.not_ge,l.not_ge]

variable {s t : ℝ}

theorem proj_id (s t : ℝ) (q a b c : PlaneCircle) :
    area a b q*(proj s t c-proj s t a) + area c a q*(proj s t b-proj s t a) =
      area a b c*(proj s t q-proj s t a) := by
  unfold proj area
  ring

private theorem index_low (h : 0 < area a b c) (ha : proj s t a ≤ proj s t q)
    (hb : proj s t q < proj s t b) (hc : proj s t q < proj s t c) :
    0 ≤ index (proj s t) q a b c := by
  have hh : area c a q < 0 → 0 < area a b q := by
    intro hy
    by_contra! hx
    linarith only [proj_id s t q a b c,mul_nonneg h.le (sub_nonneg.mpr ha),
      mul_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.mpr (ha.trans hc.le)),
      mul_neg_of_neg_of_pos hy (sub_pos.mpr (ha.trans_lt hb))]
  simp only [index,ray]
  split_ifs <;> grind

private theorem index_high (h : 0 < area a b c) (ha : proj s t q < proj s t a)
    (hb : proj s t b ≤ proj s t q) (hc : proj s t c ≤ proj s t q) :
    0 ≤ index (proj s t) q a b c := by
  have hh : area a b q < 0 → 0 < area c a q := by
    intro hy
    by_contra! hx
    linarith only [proj_id s t q a b c,mul_neg_of_pos_of_neg h (sub_neg.mpr ha),
      mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr (hb.trans ha.le)),
      mul_nonneg_of_nonpos_of_nonpos hy.le (sub_nonpos.mpr (hc.trans ha.le))]
  simp only [index,ray]
  split_ifs <;> grind

theorem index_nonneg (s t : ℝ) (q : PlaneCircle) (h : 0 < area a b c) :
    0 ≤ index (proj s t) q a b c := by
  have h' := h
  rw [area_cycle] at h'
  have h'' := h'
  rw [area_cycle] at h''
  have e := index_cycle (proj s t) q a b c
  have e' := index_cycle (proj s t) q b c a
  rcases le_or_gt (proj s t a) (proj s t q) with ha|ha <;>
    rcases le_or_gt (proj s t b) (proj s t q) with hb|hb <;>
    rcases le_or_gt (proj s t c) (proj s t q) with hc|hc
  · simp [index,ray,ha.not_gt,hb.not_gt,hc.not_gt]
  · rw [e,e']; exact index_high h'' hc ha hb
  · rw [e]; exact index_high h' hb hc ha
  · exact index_low h ha hb hc
  · exact index_high h ha hb hc
  · rw [e]; exact index_low h' hb hc ha
  · rw [e,e']; exact index_low h'' hc ha hb
  · rw [index_zero ha hb hc]

theorem proj_total (s t : ℝ) (q a b c : PlaneCircle) :
    area b c q*(proj s t a-proj s t q) + area c a q*(proj s t b-proj s t q) +
      area a b q*(proj s t c-proj s t q) = 0 := by
  unfold proj area
  ring

theorem proj_nonconstant (h : 0 < area a b c) (hS : s ≠ 0 ∨ t ≠ 0)
    (h1 : proj s t a = proj s t b) (h2 : proj s t a = proj s t c) : False := by
  unfold proj at h1 h2
  rcases hS with hS|hS
  · apply (mul_ne_zero hS h.ne')
    unfold area
    linarith only [congrArg (fun z => z*(c.y-a.y)) h1,congrArg (fun z => z*(b.y-a.y)) h2]
  apply (mul_ne_zero hS h.ne')
  unfold area
  linarith only [congrArg (fun z => z*(c.x-a.x)) h1,congrArg (fun z => z*(b.x-a.x)) h2]

theorem index_one (h : 0 < area a b c) (hS : s ≠ 0 ∨ t ≠ 0)
    (hi : interior q a b c) : index (proj s t) q a b c = 1 := by
  obtain ⟨hu,hv,hw⟩ := hi
  have he := proj_total s t q a b c
  have h1 : ¬(proj s t a ≤ proj s t q ∧ proj s t b ≤ proj s t q ∧ proj s t c ≤ proj s t q) := by
    rintro ⟨ha,hb,hc⟩
    have hu' := mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr hc)
    have hv' := mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr ha)
    have hw' := mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr hb)
    have eq {x y : ℝ} (hy : 0 < y) (e : y*(x-proj s t q) = 0) : x = proj s t q :=
      sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hy.ne')
    have ea := eq (x := proj s t a) hv (by linarith)
    have eb := eq (x := proj s t b) hw (by linarith)
    have ec := eq (x := proj s t c) hu (by linarith)
    exact proj_nonconstant h hS (ea.trans eb.symm) (ea.trans ec.symm)
  have h2 : ¬(proj s t q < proj s t a ∧ proj s t q < proj s t b ∧ proj s t q < proj s t c) := by
    rintro ⟨ha,hb,hc⟩
    exact (add_pos (add_pos (mul_pos hv (sub_pos.mpr ha))
      (mul_pos hw (sub_pos.mpr hb))) (mul_pos hu (sub_pos.mpr hc))).ne' he
  simp only [index,ray,hu,hv,hw,hu.not_gt,hv.not_gt,hw.not_gt,and_true,and_false,if_false]
  split_ifs <;> grind

variable {F : Finset (Tri V)} {o : Tri V}

def Tri.sumEdges {G : Type} [AddCommGroup G] (t : Tri V) (w : V → V → G) :=
  w t.a t.b + w t.b t.c + w t.c t.a

def Boundary (F : Finset (Tri V)) (o : Tri V) :=
  ∀ (G : Type) [AddCommGroup G] (w : V → V → G), (∀ i j, w j i = -w i j) →
    ∑ t ∈ F, t.sumEdges w = o.sumEdges w

def Tri.strictAt (t : Tri V) (p : V → PlaneCircle) (q : PlaneCircle) :=
  interior q (p t.a) (p t.b) (p t.c)

def Tri.sign (t : Tri V) (p : V → PlaneCircle) := area (p t.a) (p t.b) (p t.c)

def Tri.idx (t : Tri V) (p : V → PlaneCircle) (f : PlaneCircle → ℝ) (q : PlaneCircle) :=
  index f q (p t.a) (p t.b) (p t.c)

theorem Boundary.sum (hb : Boundary F o) (p : V → PlaneCircle)
    (f : PlaneCircle → ℝ) (q : PlaneCircle) :
    ∑ t ∈ F, t.idx p f q = o.idx p f q :=
  hb ℤ (fun i j => ray f q (p i) (p j)) (fun _ _ => ray_reverse _ _ _ _)

theorem Boundary.sign (hb : Boundary F o) (hp : ∀ t ∈ F, 0 < t.sign p)
    (hne : F.Nonempty) : 0 < o.sign p := by
  let w (i j : V) := (p i).x*(p j).y - (p i).y*(p j).x
  have he (t : Tri V) : t.sign p = t.sumEdges w := by
    unfold Tri.sign Tri.sumEdges area w
    ring
  rw [he,← hb ℝ w (fun _ _ => by unfold w; ring)]
  exact Finset.sum_pos (fun i hi => by rw [← he]; exact hp i hi) hne

theorem Boundary.unique (hb : Boundary F o) (hp : ∀ t ∈ F, 0 < t.sign p)
    {i j : Tri V} (hi : i ∈ F) (hj : j ∈ F)
    (h1 : i.strictAt p q) (h2 : j.strictAt p q) : i = j := by
  by_contra hn
  let f := proj 1 0
  have he : ∑ t ∈ ({i,j} : Finset (Tri V)), t.idx p f q ≤ ∑ t ∈ F, t.idx p f q :=
    Finset.sum_le_sum_of_subset_of_nonneg (by intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption)
      (fun t ht _ => index_nonneg _ _ _ (hp t ht))
  have ha : i.idx p f q = 1 := index_one (hp i hi) (Or.inl one_ne_zero) h1
  have hc : j.idx p f q = 1 := index_one (hp j hj) (Or.inl one_ne_zero) h2
  rw [hb.sum,Finset.sum_pair hn,ha,hc] at he
  have hu : o.idx p f q ≤ 1 := index_le _ _ _ _ _
  omega

theorem Boundary.probe (hb : Boundary F o) (hp : ∀ t ∈ F, 0 < t.sign p)
    {i : Tri V} (hi : i ∈ F) (h1 : i.strictAt p q) (hS : s ≠ 0 ∨ t ≠ 0)
    (ha : proj s t q < proj s t (p o.a)) (hb' : proj s t q < proj s t (p o.b))
    (hc : proj s t q < proj s t (p o.c)) : False := by
  have he : 0 < ∑ j ∈ F, j.idx p (proj s t) q :=
    Finset.sum_pos' (fun j hj => index_nonneg _ _ _ (hp j hj))
      ⟨i,hi,by unfold Tri.idx; rw [index_one (hp i hi) hS h1]; norm_num⟩
  rw [hb.sum] at he
  exact he.ne' (index_zero ha hb' hc)

end
end CFMP7.Winding.Radii
