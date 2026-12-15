import Lean_Code.Proofs.Family.Observer
import Lean_Code.Proofs.Descent.TurnMarking

/-! R2 §3. The light-cone endpoint map from an arbitrary observer
in the inner half-space identifies the entire plane with its ideal
outer disk. The crossing before the endpoint is unique. -/
noncomputable section
namespace CFMPA.Descent.IdealDisk
open CFMP7.Spec CFMP7.Descent.Rigidity CFMPA.Quant.Axis.Poles
open Real Set
open scoped unitInterval

def disk (v : V4) : Set Space := {u | ∑ i, u i ^ 2 = 1 ∧ 0 < lorentz (light u) v}
def closedDisk (v : V4) : Set Space := {u | ∑ i, u i ^ 2 = 1 ∧ 0 ≤ lorentz (light u) v}

variable {v : V4} {o : H}

theorem closed_disjoint {J : Type} {n : J → V4} (hn : WallNormals n)
    {i j : J} (ne : i ≠ j) (sep : lorentz (n i) (n j) < -1) :
    Disjoint (closedDisk (n i)) (closedDisk (n j)) := by
  apply Set.disjoint_left.mpr
  rintro u ⟨hu,hi⟩ ⟨_,hj⟩
  have hv : lorentz (n i+n j) (n i+n j) < 0 := by
    rw [lorentz_add,lorentz_swap (n i) _,lorentz_swap (n j) _,lorentz_add,lorentz_add,
      hn.1,hn.1,lorentz_swap (n j) (n i)]
    linarith
  obtain ⟨x,a,_,hx,_⟩ := timelike_lift hv
  have hp := x.property.2
  rw [hx,Pi.smul_apply,smul_eq_mul] at hp
  have ha := pos_of_mul_pos_left hp (hn.2 _ _ ne).2.le
  have h := (light_sign x.property.1 hu).mp x.property.2
  rw [hx,lorentz_swap,lorentz_scale,lorentz_add,lorentz_swap (n i),lorentz_swap (n j)] at h
  exact h.not_ge (mul_nonneg ha.le (add_nonneg hi hj))

theorem end_dir (ho : lorentz o.val v < 0) (x : ↥(plane v)) :
    direction (endVec o x.val) ∈ disk v := by
  have hx : lorentz x.val.val v = 0 := x.property
  have hp := end_future (show x.val ≠ o by intro e;rw [e] at hx; exact ho.ne hx)
  obtain ⟨hu,he⟩ := direction_unit (end_null o x.val) (fun h => hp.ne' (congrFun h 0))
  refine ⟨hu,?_⟩
  have hs : 0 < lorentz (endVec o x.val) v := by
    rw [endVec,lorentz_add,lorentz_scale,hx,zero_add]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (rayCoeff_pos _ _)) ho
  rw [he,lorentz_scale] at hs
  exact pos_of_mul_pos_right hs hp.le

def parameter (o : H) (u : ↥(disk v)) := -lorentz o.val v / lorentz (light u.val) v
def ray (o : H) (u : ↥(disk v)) (t : ℝ) := o.val + t • light u.val

theorem ray_time (o : H) (u : ↥(disk v)) {t : ℝ} (ht : 0 < t) :
    0 < ray o u t 0 := by
  change 0 < o.val 0 + t * 1
  simpa using add_pos o.property.2 ht

theorem ray_norm (o : H) (u : ↥(disk v)) {t : ℝ} (ht : 0 < t) :
    lorentz (ray o u t) (ray o u t) < -1 := by
  unfold ray
  rw [lorentz_add,lorentz_scale,lorentz_swap o.val (_+_),lorentz_swap (light _) (_+_),
    lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,light_null u.property.1,
    o.property.1,lorentz_swap o.val (light _)]
  linarith [mul_neg_of_pos_of_neg ht ((light_sign o.property.1 u.property.1).mp o.property.2)]

theorem unique_crossing (o : H) (u : ↥(disk v)) (t : ℝ) :
    lorentz (ray o u t) v = 0 ↔ t = parameter o u := by
  rw [ray,lorentz_add,lorentz_scale,parameter,eq_div_iff u.property.2.ne']
  constructor <;> intro h <;> linarith

theorem para_pos (ho : lorentz o.val v < 0) (u : ↥(disk v)) : 0 < parameter o u :=
  div_pos (neg_pos.mpr ho) u.property.2

def crossing (ho : lorentz o.val v < 0) (u : ↥(disk v)) : ↥(plane v) :=
  let w := ray o u (parameter o u)
  have hn : lorentz w w < 0 := (ray_norm o u (para_pos ho u)).trans (by norm_num)
  let a := (√(-lorentz w w))⁻¹
  have ha : 0 < a := inv_pos.mpr (sqrt_pos.mpr (neg_pos.mpr hn))
  have he : lorentz (a • w) (a • w) = -1 := by
    rw [lorentz_scale,lorentz_swap w _,lorentz_scale,← mul_assoc,← pow_two]
    unfold a
    rw [inv_pow,sq_sqrt (neg_nonneg.mpr hn.le)]
    field_simp [hn.ne]
  ⟨⟨a • w,he,mul_pos ha (ray_time o u (para_pos ho u))⟩,by
    change lorentz (a • w) v = 0
    rw [lorentz_scale,show lorentz w v = 0 from (unique_crossing o u _).mpr rfl,mul_zero]⟩

private theorem scale_unique (o x : H) {a : ℝ} (ha : a < 1)
    (h : lorentz (x.val + (-a) • o.val) (x.val + (-a) • o.val) = 0) :
    rayCoeff o x = a := by
  have eq (b : ℝ) (hb : lorentz (x.val + (-b) • o.val) (x.val + (-b) • o.val) = 0) :
      1 + 2 * b * lorentz x.val o.val + b ^ 2 = 0 := by
    rw [lorentz_add,lorentz_scale,lorentz_swap x.val (_+_),lorentz_swap o.val (_+_),
      lorentz_add,lorentz_scale,lorentz_add,lorentz_scale,lorentz_swap o.val x.val,
      x.property.1,o.property.1] at hb
    linarith
  have neg : 2 * lorentz x.val o.val + rayCoeff o x + a < 0 := by
    linarith [product_one x o,rayCoeff_le o x]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (rayCoeff o x - a) * (2 * lorentz x.val o.val + rayCoeff o x + a) = 0 by
    linear_combination eq _ (end_null o x) - eq _ h)).resolve_right neg.ne

theorem from_crossing (ho : lorentz o.val v < 0) (u : ↥(disk v)) :
    direction (endVec o (crossing ho u).val) = u.val := by
  let t := parameter o u
  let w := ray o u t
  let a := (√(-lorentz w w))⁻¹
  let x := (crossing ho u).val
  have ht := para_pos ho u
  have hn : lorentz w w < -1 := ray_norm o u ht
  have ha : 1 < √(-lorentz w w) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hpos : 0 < a*t := mul_pos (inv_pos.mpr (by linarith)) ht
  have he : x.val + (-a) • o.val = (a*t) • light u.val := by
    change a • (o.val + t • light u.val) + (-a) • o.val = _
    rw [smul_add,← mul_smul,neg_smul,add_comm,← add_assoc,neg_add_cancel,zero_add]
  have h : rayCoeff o x = a := by
    apply scale_unique _ _ (inv_lt_one_of_one_lt₀ ha)
    rw [he,lorentz_scale,lorentz_swap _ (_ • _),lorentz_scale,light_null u.property.1]
    simp
  change direction (endVec o x) = _
  rw [endVec,h,he]
  funext k
  rw [direction,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ hpos.ne']
  fin_cases k <;> exact div_one _

theorem to_crossing (ho : lorentz o.val v < 0) (x : ↥(plane v)) :
    crossing ho ⟨_,end_dir ho x⟩ = x := by
  let u : ↥(disk v) := ⟨_,end_dir ho x⟩
  let w := endVec o x.val
  let c := rayCoeff o x.val
  have hx : lorentz x.val.val v = 0 := x.property
  have hp := end_future (show x.val ≠ o by intro e;rw [e] at hx; exact ho.ne hx)
  have hc : 0 < c := rayCoeff_pos _ _
  have hw : w = w 0 • light u.val :=
    (direction_unit (end_null o x.val) (fun h => hp.ne' (congrFun h 0))).2
  have h : c • ray o u (w 0/c) = x.val.val := by
    rw [ray,smul_add,← mul_smul,mul_div_cancel₀ _ hc.ne',← hw]
    change c • o.val + (x.val.val + (-c) • o.val) = _
    rw [neg_smul,add_comm _ (-_),← add_assoc,add_neg_cancel,zero_add]
  have he : w 0/c = parameter o u := by
    apply (unique_crossing o u _).mp
    rw [← h,lorentz_scale] at hx
    exact (mul_eq_zero.mp hx).resolve_left hc.ne'
  rw [he] at h
  have he' : ray o u (parameter o u) = c⁻¹ • x.val.val := by
    rw [← h,inv_smul_smul₀ hc.ne']
  apply Subtype.ext
  apply Subtype.ext
  change CFMP7.Descent.Rigidity.normalize (ray o u (parameter o u)) = x.val.val
  rw [he',CFMP7.Descent.Rigidity.normalize,lorentz_scale,lorentz_swap _ (_ • _),lorentz_scale,x.val.property.1]
  rw [show -(c⁻¹ * (c⁻¹ * -1)) = (c⁻¹)^2 by ring,sqrt_sq (inv_pos.mpr hc).le,inv_inv,
    smul_inv_smul₀ hc.ne']

def radial (ho : lorentz o.val v < 0) : ↥(plane v) ≃ₜ ↥(disk v) where
  toFun x := ⟨_,end_dir ho x⟩
  invFun := crossing ho
  left_inv := to_crossing ho
  right_inv u := Subtype.ext (from_crossing ho u)
  continuous_toFun := by
    have hc : Continuous (fun x : ↥(plane v) => endVec o x.val) :=
      end_cont continuous_const continuous_subtype_val
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    exact ((continuous_apply k.succ).comp hc).div ((continuous_apply 0).comp hc) fun x =>
      (end_future (show x.val ≠ o by intro e; exact ho.ne (e ▸ x.property))).ne'
  continuous_invFun := by
    let w (u : ↥(disk v)) := ray o u (parameter o u)
    have hl : Continuous (fun u : ↥(disk v) => light u.val) := by
      apply continuous_pi
      intro k
      fin_cases k <;> simp [light] <;> first | exact continuous_const | exact (continuous_apply _).comp continuous_subtype_val
    have hw : Continuous w := by
      have h : Continuous (fun u : ↥(disk v) => lorentz (light u.val) v) := by
        unfold lorentz;fun_prop
      exact continuous_const.add ((continuous_const.div h fun u => u.property.2.ne').smul hl)
    have hn : Continuous (fun u => lorentz (w u) (w u)) := by unfold lorentz; fun_prop
    exact (((hn.neg.sqrt.inv₀ (fun u => (Real.sqrt_pos.mpr (neg_pos.mpr
      ((ray_norm o u (para_pos ho u)).trans (by norm_num)))).ne')).smul hw).subtype_mk _).subtype_mk _

variable {J : Type} {n : J → V4}

theorem inside (hn : WallNormals n) (ho : o ∈ interior (wallRegion n)) (i : J) :
    lorentz o.val (n i) < 0 :=
  (show lorentz o.val (n i) ≤ 0 from interior_subset ho i).lt_of_ne
    (fun h => wall_not_int (hn.1 i) h ho)

theorem before (hn : WallNormals n) (ho : o ∈ interior (wallRegion n)) (i : J)
    (u : ↥(disk (n i))) (s : I) (j : J) (h : i ≠ j) :
    lorentz (Marking.arc s o (crossing (inside hn ho i) u).val).val (n j) < 0 := by
  let x := crossing (inside hn ho i) u
  change lorentz (CFMP7.Descent.Rigidity.normalize (Marking.chord s o x.val)) (n j) < 0
  rw [CFMP7.Descent.Rigidity.normalize,lorentz_scale]
  apply mul_neg_of_pos_of_neg (inv_pos.mpr (sqrt_pos.mpr (neg_pos.mpr (Marking.chord_norm _ _ _))))
  rw [Marking.chord,lorentz_add,lorentz_scale,lorentz_scale]
  rcases s.property.1.eq_or_lt with h'|h'
  · rw [← h',sub_zero,one_mul,zero_mul,add_zero]
    exact inside hn ho j
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.property.2) (inside hn ho j).le)
    (mul_neg_of_pos_of_neg h' (hn.strict h x.property))

theorem outer_disjoint (hn : WallNormals n) {i j : J} (ne : i ≠ j)
    (sep : lorentz (n i) (n j) < -1) :
    Disjoint {x : H | 0 ≤ lorentz x.val (n i)} {x : H | 0 ≤ lorentz x.val (n j)} := by
  apply Set.disjoint_left.mpr
  intro y hi hj
  have hv : lorentz (n i+n j) (n i+n j) < 0 := by
    rw [lorentz_add,lorentz_swap (n i) _,lorentz_swap (n j) _,lorentz_add,lorentz_add,
      hn.1,hn.1,lorentz_swap (n j) (n i)]
    linarith
  obtain ⟨x,a,_,hx,_⟩ := timelike_lift hv
  have hp := x.property.2
  rw [hx,Pi.smul_apply,smul_eq_mul] at hp
  have ha := pos_of_mul_pos_left hp (hn.2 _ _ ne).2.le
  have h : lorentz x.val y.val < 0 := by linarith [product_one x y]
  rw [hx,lorentz_scale,lorentz_add,lorentz_swap (n i),lorentz_swap (n j)] at h
  exact h.not_ge (mul_nonneg ha.le (add_nonneg hi hj))

theorem closure_sub (v : V4) : closure (disk v) ⊆ closedDisk v := by
  have hc : Continuous (fun u : Space => lorentz (light u) v) := by
    simp [lorentz,light];fun_prop
  exact closure_minimal (fun _ h => ⟨h.1,h.2.le⟩)
    ((isClosed_eq (show Continuous (fun u : Space => ∑ i, u i ^ 2) by fun_prop)
      continuous_const).inter (isClosed_le continuous_const hc))

theorem metric_disjoint {V : Type} [Fintype V] {P : CFMP7.Realization.Pairing V}
    (M : Marking.MetricTarget P) {i j : M.I} (ne : i ≠ j) :
    Disjoint (closure (disk (M.n i))) (closure (disk (M.n j))) ∧
    Disjoint {x : H | 0 ≤ lorentz x.val (M.n i)} {x : H | 0 ≤ lorentz x.val (M.n j)} := by
  letI := M.metric
  exact ⟨(closed_disjoint M.hn ne (M.chamber.sep i j ne)).mono (closure_sub _) (closure_sub _),
    outer_disjoint M.hn ne (M.chamber.sep i j ne)⟩

end CFMPA.Descent.IdealDisk
