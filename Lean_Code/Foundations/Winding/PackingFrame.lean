import Lean_Code.Foundations.Winding.SupportContacts
import Lean_Code.Foundations.Winding.Axial

/-! R2. Center a finite oriented Lorentz circle packing with the sum of its
unit normals. This avoids contact-centroid normalization. -/
namespace CFMP7.Winding
open Ball Spec Frame Real
noncomputable section
open scoped Classical

structure CircleFrame {V : Type} (D : Ball.Complex V) (n : V → V4) : Prop where
  unit : ∀ i, lorentz (n i) (n i) = 1
  separate : ∀ i j, i ≠ j → lorentz (n i) (n j) ≤ -1
  contact : ∀ i j, rim D i j → lorentz (n i) (n j) = -1
  support : ∀ x a b, Facet D x a b → ∀ w, w ≠ x → w ≠ a → w ≠ b →
    0 < det4 (n x) (n a) (n b) (n w)

theorem det4_scale (a b c d : ℝ) (u v w z : V4) :
    det4 (a • u) (b • v) (c • w) (d • z) = a*b*c*d*det4 u v w z := by
  let A := Matrix.of ![u,v,w,z]
  have he : Matrix.of ![a • u,b • v,c • w,d • z] =
      Matrix.diagonal ![a,b,c,d] * A := by
    ext i j
    fin_cases i <;> simp [A,Matrix.diagonal_mul]
  unfold det4
  rw [he,Matrix.det_mul,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ,A,mul_assoc]

private theorem pole_map {u : V4} (hu : lorentz u u = -1) :
    ∃ M : Ball.Mat4, M.det = 1 ∧
      (∀ x y, lorentz (M.mulVec x) (M.mulVec y) = lorentz x y) ∧ M.mulVec u = pole := by
  obtain ⟨F,hF,hFu⟩ : ∃ F : V4 →ₗ[ℝ] V4, (∀ x y, lorentz (F x) (F y) = lorentz x y)
      ∧ F u = pole := by
    by_cases h : 0 < u 0
    · exact ⟨boost u, boost_inner _,boost_center hu h⟩
    have hu' : lorentz (-u) (-u) = -1 := by simpa [lorentz] using hu
    have h' : 0 < (-u) 0 := by
      simp only [Pi.neg_apply]
      unfold lorentz at hu
      nlinarith [sq_nonneg (u 1),sq_nonneg (u 2),sq_nonneg (u 3)]
    exact ⟨-boost (-u),fun x y => by
      simp only [LinearMap.neg_apply]
      simpa [lorentz] using boost_inner (-u) x y,
      by simpa using boost_center hu' h'⟩
  let M := LinearMap.toMatrix' F
  have hm (x : V4) : M.mulVec x = F x := LinearMap.toMatrix'_mulVec F x
  have hi (x y : V4) : lorentz (M.mulVec x) (M.mulVec y) = lorentz x y := by
    rw [hm,hm,hF]
  rcases det_pm M hi with hd | hd
  · exact ⟨M,hd,hi,(hm _).trans hFu⟩
  refine ⟨flipY * M, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul,hd,flipY,Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]
  · intro x y
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← hi x y]
    simp [lorentz,flipY,Matrix.mulVec_diagonal]
  · rw [← Matrix.mulVec_mulVec,hm,hFu]
    funext j
    fin_cases j <;> simp [flipY,pole,Matrix.mulVec_diagonal]

variable {V : Type} [Fintype V] {D : Ball.Complex V} {n : V → V4}

private theorem lorentz_sum (n : V → V4) (x : V4) :
    lorentz (∑ i, n i) x = ∑ i, lorentz (n i) x := by
  simp [lorentz, Finset.sum_apply,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]

theorem CircleFrame.sum_neg (hn : CircleFrame D n) (h : Qualified D) (x : V) :
    lorentz (∑ i, n i) (n x) < 0 := by
  obtain ⟨a,b,ho⟩ := h.2.1 x
  obtain ⟨t,ht,_⟩ := ho.1.2.2.2
  have hc : 4 ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective t (D.simple t ht)
  let s := Finset.univ.erase x
  have hs : 3 ≤ s.card := by
    simp [s]
    omega
  have he : ∑ i ∈ s, lorentz (n i) (n x) ≤ ∑ _i ∈ s, (-1 : ℝ) :=
    Finset.sum_le_sum (fun i hi => hn.separate _ _ (Finset.mem_erase.mp hi).1)
  have hc' : (3:ℝ) ≤ s.card := by exact_mod_cast hs
  rw [lorentz_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),hn.unit]
  simp only [Finset.sum_const,nsmul_eq_mul] at he
  change 1 + ∑ i ∈ s, lorentz (n i) (n x) < 0
  linarith only [he,hc']

theorem CircleFrame.recenter [Nonempty V] (hn : CircleFrame D n) (h : Qualified D) :
    ∃ (m : V → V4) (c : ℝ), CircleFrame D m ∧ 0 < c ∧
      (∀ i, 0 < m i 0) ∧ (∑ i, m i) = c • pole := by
  let s := ∑ i, n i
  have hs : lorentz s s < 0 := by
    rw [show lorentz s s = ∑ i, lorentz (n i) s from lorentz_sum _ _]
    exact Finset.sum_neg (fun i _ => (lorentz_comm _ _).trans_lt (hn.sum_neg h i))
      Finset.univ_nonempty
  let c := √(-lorentz s s)
  let u := c⁻¹ • s
  have hc : 0 < c := Real.sqrt_pos.mpr (neg_pos.mpr hs)
  have he : c^2 = -lorentz s s := Real.sq_sqrt (neg_pos.mpr hs).le
  have hu : lorentz u u = -1 := by
    have hu' : lorentz u u = c⁻¹ ^ 2 * lorentz s s := by simp [u,lorentz]; ring
    rw [hu', inv_pow, he]
    field_simp
    rw [div_self hs.ne]
  obtain ⟨M,hd,hi,hM⟩ := pole_map hu
  let m := fun i => M.mulVec (n i)
  have hm : M.mulVec s = c • pole := by
    rw [← hM,← Matrix.mulVec_smul,show c • u = s from smul_inv_smul₀ hc.ne' _]
  refine ⟨m,c,⟨fun i => (hi _ _).trans (hn.unit i),
    fun i j he => (hi _ _).trans_le (hn.separate i j he),
    fun i j hr => (hi _ _).trans (hn.contact i j hr),?_⟩,hc,?_,?_⟩
  · intro x a b hf w hx ha hb
    unfold m
    rw [det4_mulVec,hd,mul_one]
    exact hn.support _ _ _ hf _ hx ha hb
  · intro i
    have hneg : lorentz (M.mulVec s) (m i) < 0 := (hi _ _).trans_lt (hn.sum_neg h i)
    rw [hm] at hneg
    simp [lorentz,pole] at hneg
    exact pos_of_mul_pos_right hneg hc.le
  exact (map_sum (Matrix.mulVecLin M) n Finset.univ).symm.trans hm

def projectCircle (n : V4) : V3 := fun j => n j.succ / n 0

theorem project_lift {n : V4} (h : 0 < n 0) :
    Ball.lift (projectCircle n) = (n 0)⁻¹ • n := by
  ext i
  fin_cases i <;> simp [Ball.lift,projectCircle,div_eq_mul_inv,h.ne'] <;> ring

theorem project_dot {n m : V4} (hn : 0 < n 0) (hm : 0 < m 0) :
    dot (projectCircle n) (projectCircle m) =
      1 + lorentz n m / (n 0 * m 0) := by
  simp [dot,projectCircle,lorentz,Fin.sum_univ_succ]
  field_simp
  ring

theorem project_tangent {n m : V4} (hn : 0 < n 0) (hm : 0 < m 0)
    (hu : lorentz n n = 1) (hv : lorentz m m = 1) (he : lorentz n m = -1) :
    ∃ r, Tangent (projectCircle n) (projectCircle m) r := by
  have hs := add_pos hn hm
  let a := n 0 / (n 0 + m 0)
  let b := m 0 / (n 0 + m 0)
  refine ⟨_,a,b,div_pos hn hs,div_pos hm hs,?_,rfl,?_,?_⟩
  · unfold a b
    rw [← add_div,div_self hs.ne']
  · rw [dot_chord,dot_flip (projectCircle m),project_dot hn hn,project_dot hn hm,hu,he]
    unfold a b
    field_simp
    ring
  · rw [dot_chord,project_dot hn hm,project_dot hm hm,hv,he]
    unfold a b
    field_simp
    ring

omit [Fintype V] in
theorem CircleFrame.side (hn : CircleFrame D n) {x a b : V} (hf : Facet D x a b)
    (w : V) : 0 ≤ det4 (n x) (n a) (n b) (n w) := by
  by_cases hx : w = x
  · subst w
    exact le_of_eq (Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 3) (by decide)
      (M := Matrix.of ![n x,n a,n b,n x]) rfl).symm
  by_cases ha : w = a
  · subst w
    exact le_of_eq (Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 3) (by decide)
      (M := Matrix.of ![n x,n a,n b,n a]) rfl).symm
  by_cases hb : w = b
  · subst w
    exact le_of_eq (Matrix.det_zero_of_row_eq (i := (2 : Fin 4)) (j := 3) (by decide)
      (M := Matrix.of ![n x,n a,n b,n b]) rfl).symm
  exact (hn.support _ _ _ hf _ hx ha hb).le

theorem CircleFrame.pole_side (hn : CircleFrame D n) {x a b : V} (hf : Facet D x a b)
    {c : ℝ} (hc : 0 < c) (hs : ∑ i, n i = c • pole) :
    0 < det4 (n x) (n a) (n b) pole := by
  let F := lastRow (n x) (n a) (n b)
  have he : 0 < ∑ i, F (n i) := by
    apply Finset.sum_pos' (fun i _ => hn.side hf i)
    obtain ⟨_,t,ht,σ,_,rfl,rfl,rfl⟩ := hf
    have hh := (D.simple t ht).comp σ.injective
    refine ⟨t (σ 3),Finset.mem_univ _,?_⟩
    exact hn.support _ _ _ (by
      constructor
      · assumption
      · exact ⟨t,ht,σ,by assumption,rfl,rfl,rfl⟩)
        _ (hh.ne (by decide)) (hh.ne (by decide)) (hh.ne (by decide))
  rw [← map_sum,hs,map_smul,smul_eq_mul] at he
  exact pos_of_mul_pos_right he hc.le

theorem CircleFrame.project_mesh (hn : CircleFrame D n) (h : Qualified D)
    {c : ℝ} (hc : 0 < c) (hm : ∀ i, 0 < n i 0) (hs : ∑ i, n i = c • pole) :
    Mesh D (fun i => projectCircle (n i)) := by
  let p := fun i => projectCircle (n i)
  have hp : Facing D p := by
    intro t ht x a b ho hu
    have hf : Facet D x a b := ⟨hu,t,ht,ho⟩
    constructor
    · intro w
      unfold faceSide p
      simp only [project_lift (hm _),det4_scale]
      exact mul_nonneg (by repeat' first | apply mul_pos | apply mul_nonneg | apply le_of_lt | apply inv_pos.mpr | exact hm _) (hn.side hf w)
    intro w hx ha hb
    unfold faceSide p
    simp only [project_lift (hm _),det4_scale]
    exact mul_pos (by repeat' first | apply mul_pos | apply mul_nonneg | apply le_of_lt | apply inv_pos.mpr | exact hm _) (hn.support _ _ _ hf _ hx ha hb)
  have hb : Balanced D := Ball.balanced h
  refine ⟨?_,?_,hp.edgeCones hb h.2.1,?_,fun _ _ _ _ _ ha _ h1 h2 =>
    hp.distinct hb ha h1 h2⟩
  · intro x
    rw [project_dot (hm x) (hm x),hn.unit]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos (hm x) (hm x)))
  · intro t ht x a b ho hu
    have hf : Facet D x a b := ⟨hu,t,ht,ho⟩
    refine ⟨?_,(hp t ht _ _ _ ho hu).2⟩
    change 0 < det4 _ _ _ pole
    rw [project_lift (hm x),project_lift (hm a),project_lift (hm b),
      show pole = (1:ℝ) • pole by rw [one_smul],det4_scale]
    exact mul_pos (by repeat' first | apply mul_pos | apply mul_nonneg | apply le_of_lt | apply inv_pos.mpr | exact hm _ | exact zero_lt_one) (hn.pole_side hf hc hs)
  intro x y he
  exact project_tangent (hm x) (hm y) (hn.unit x) (hn.unit y) (hn.contact x y he)

theorem CircleFrame.mesh (hn : CircleFrame D n) (h : Qualified D) : ∃ p, Mesh D p := by
  haveI : Nonempty V := by
    obtain ⟨e⟩ := h.1
    obtain ⟨u,hu⟩ := e.symm ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨t,_⟩ := hu.2.2
    exact ⟨t 0⟩
  obtain ⟨m,c,hfm,hc,hm,hs⟩ := hn.recenter h
  exact ⟨_,hfm.project_mesh h hc hm hs⟩

end
end CFMP7.Winding
