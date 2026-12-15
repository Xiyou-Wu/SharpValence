import Lean_Code.Foundations.Winding.Centering
import Lean_Code.Foundations.Winding.Homology
import Lean_Code.Foundations.Geometry.Short
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A supporting functional on a triangle, even one containing an axial
vertex, gives a common half-plane for all its nonaxial rays. -/
namespace CFMP7.Winding
open Ball Spec
noncomputable section

private def send3 (i j k : Fin 4) : Equiv.Perm (Fin 4) :=
  let a := Equiv.swap 0 i
  let b := Equiv.swap 1 (a.symm j)
  (Equiv.swap 2 (b.symm (a.symm k))).trans (b.trans a)

private theorem send3_spec : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    send3 i j k 0 = i ∧ send3 i j k 1 = j ∧ send3 i j k 2 = k := by decide

variable {V : Type} {D : Ball.Complex V} {p : V → V3} {t : Tet V} {x y z : V}

theorem face_order (h : x ≠ y) (hx : x ≠ z) (hy : y ≠ z)
    (ht : contains t x y) (hz : z ∈ Set.range t) :
    oriented t x y z ∨ oriented t y x z := by
  obtain ⟨⟨i,rfl⟩,j,rfl⟩ := ht
  obtain ⟨k,rfl⟩ := hz
  obtain ⟨hi,hj,hk⟩ := send3_spec i j k (mt (congrArg t) h) (mt (congrArg t) hx)
    (mt (congrArg t) hy)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (send3 i j k)) with he|he
  · exact .inl ⟨_,he,congrArg t hi,congrArg t hj,congrArg t hk⟩
  · right
    refine ⟨send3 i j k * Equiv.swap 0 1, ?_, ?_, ?_, ?_⟩
    · rw [map_mul, he, Equiv.Perm.sign_swap (by decide)]
      simp
    · simp [hj]
    · simp [hi]
    · exact congrArg t hk

private theorem oriented_support (hp : Representative D p) (ht : t ∈ D.blocks)
    (ho : oriented t x y z) (hf : outer D x y z) :
    ∃ L : V4 →ₗ[ℝ] ℝ, L (Ball.lift (p x)) = 0 ∧ L (Ball.lift (p y)) = 0 ∧
      L (Ball.lift (p z)) = 0 ∧ ∀ w, w ≠ x → w ≠ y → w ≠ z → 0 < L (Ball.lift (p w)) := by
  refine ⟨lastRow (Ball.lift (p x)) (Ball.lift (p y)) (Ball.lift (p z)),
    ?_, ?_, ?_, (hp.2.2 _ ht _ _ _ ho hf).2⟩
  · exact Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 3) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 3) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i := (2 : Fin 4)) (j := 3) (by decide) rfl

theorem outer_support (hp : Representative D p) (hf : outer D x y z)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hd : M.det = 1) :
    let n := fun i => M.mulVec (normal (p i))
    ∃ L : V4 →ₗ[ℝ] ℝ, L (n x) = 0 ∧ L (n y) = 0 ∧ L (n z) = 0 ∧
      ∀ w, w ≠ x → w ≠ y → w ≠ z → 0 < L (n w) := by
  obtain ⟨hxy,hxz,hyz,t,ht,h1,h2⟩ := hf.1
  obtain ⟨L,hx,hy,hz,hp'⟩ : ∃ L : V4 →ₗ[ℝ] ℝ, L (Ball.lift (p x)) = 0 ∧
      L (Ball.lift (p y)) = 0 ∧ L (Ball.lift (p z)) = 0 ∧
      ∀ w, w ≠ x → w ≠ y → w ≠ z → 0 < L (Ball.lift (p w)) := by
    rcases face_order hxy hxz hyz h1 h2 with ho|ho
    · exact oriented_support hp ht ho hf
    have hr : outer D y x z := by
      unfold outer face contains at hf ⊢
      simp only [and_assoc, and_left_comm, and_comm, ne_comm] at hf ⊢
      exact hf
    obtain ⟨L,hy,hx,hz,hw⟩ := oriented_support hp ht ho hr
    exact ⟨L,hx,hy,hz,fun w a b c => hw w b a c⟩
  let F := L.comp (M⁻¹).mulVecLin
  have he (w : V) : F (M.mulVec (normal (p w))) =
      (Real.sqrt (dot (p w) (p w) - 1))⁻¹ * L (Ball.lift (p w)) := by
    change L ((M⁻¹).mulVec (M.mulVec (normal (p w)))) = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [hd]; exact isUnit_one),
      Matrix.one_mulVec]
    have hn : normal (p w) = (Real.sqrt (dot (p w) (p w) - 1))⁻¹ • Ball.lift (p w) := by
      funext i
      simp [normal,div_eq_mul_inv,mul_comm]
    rw [hn,map_smul,smul_eq_mul]
  refine ⟨F, by rw [he,hx,mul_zero], by rw [he,hy,mul_zero], by rw [he,hz,mul_zero],?_⟩
  intro w a b c
  rw [he]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (hp.1 w)))) (hp' w a b c)

def transverse (L : V4 →ₗ[ℝ] ℝ) : ℂ :=
  ⟨-L ![0,1,0,0], -L ![0,0,1,0]⟩

private theorem positive_weight {s t a b : ℝ} (ht : 0 < t)
    (he : t*t - s*s = 1) (ha : 1 ≤ s*a - t*b) (hb : 1 ≤ s*a + t*b) :
    0 < s*t*a + s^2*b := by
  by_cases h : 0 ≤ b
  · have hs : 0 < s*a := by linarith
    linarith only [mul_pos hs ht, mul_nonneg (sq_nonneg s) h]
  · linarith only [h, mul_le_mul_of_nonneg_left hb ht.le, congrArg (· * b) he, ht]

/-- Intersection with the axial plane is a *positive* combination of
the two axial normals, so restriction of the support to the transverse
plane has strictly negative value on the transverse component. -/
theorem transverse_pos {u v w : V4} (h : Aligned u v)
    (huv : 1 < -lorentz u v) (hu : 1 ≤ -lorentz u w) (hv : 1 ≤ -lorentz v w)
    (L : V4 →ₗ[ℝ] ℝ) (hp : 0 ≤ L u) (hq : 0 ≤ L v)
    (hs : 0 < L u ∨ 0 < L v) (hw : L w = 0) : 0 < (transverse L / rayOf w).re := by
  obtain ⟨h0,h1,⟨a,b,c,d⟩,⟨ht,ht'⟩,hs'⟩ := h
  simp [lorentz,a,b,c,d,← hs'] at h0 h1
  have he : v 3 = -u 3 := by nlinarith only [h0,h1,ht,ht']
  simp [lorentz,a,b,c,d,← hs',he] at huv hu hv
  have hunit : u 3*u 3 - u 0*u 0 = 1 := by linarith
  have hsq : 0 < u 0 ^ 2 := by linarith
  let A := u 0 * u 3 * w 0 + u 0 ^ 2 * w 3
  let B := u 0 * u 3 * w 0 + u 0 ^ 2 * (-w 3)
  let C := 2 * u 0 ^ 2 * u 3
  have hA : 0 < A := positive_weight ht hunit (by linarith) (by linarith)
  have hB : 0 < B := positive_weight ht hunit (by linarith) (by linarith)
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) hsq) ht
  have hvec : C • w = A • u + B • v +
      C • (w 1 • (![0,1,0,0] : V4) + w 2 • (![0,0,1,0] : V4)) := by
    funext j
    fin_cases j <;> simp [a,b,c,d,← hs',he,A,B,C] <;> ring
  have hval : 0 < A * L u + B * L v := by
    rcases hs with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos hA h) (mul_nonneg hB.le hq)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hA.le hp) (mul_pos hB h)
  have eq := congrArg L hvec
  simp only [map_add,map_smul,smul_eq_mul,hw,mul_zero] at eq
  have hnum : 0 < (transverse L).re * (rayOf w).re + (transverse L).im * (rayOf w).im := by
    apply pos_of_mul_pos_right _ hC.le
    simp only [transverse,rayOf]
    linarith only [eq,hval]
  have hn : rayOf w ≠ 0 := by intro h; simp [h] at hnum
  rw [Complex.div_re,← add_div]
  exact div_pos hnum (Complex.normSq_pos.mpr hn)

variable {R : Frames}

theorem outer_direction (hp : Representative D p) (hr : Concentric D t p R)
    (a : Pair) (hi : Inside D t a.1) (hx : away (axes t a) x) (hy : away (axes t a) y)
    (hf : outer D x y z) :
    let n := transformed p R a
    ∃ r : ℂ, r ≠ 0 ∧ 0 < (r / rayOf (n x)).re ∧ 0 < (r / rayOf (n y)).re ∧
      (away (axes t a) z → 0 < (r / rayOf (n z)).re) := by
  let n := transformed p R a
  let v := axes t a
  obtain ⟨hd,_,iso,hc,pos,neg,eq⟩ := hr a hi
  obtain ⟨L,ex,ey,ez,hs⟩ := outer_support hp hf hd
  have hn (i : Fin 4) : lorentz (n (v i)) (n (v i)) = 1 :=
    (iso _ _).trans (normal_unit (hp.1 _))
  have hl (i j : V) : -lorentz (n i) (n j) = X p i j := congrArg Neg.neg (iso _ _)
  have align : Aligned (n (v 0)) (n (v 1)) :=
    ⟨hn 0, hn 1, ⟨(hc 0).1,(hc 0).2,hc 1⟩, ⟨pos,neg⟩, eq⟩
  have hab := axes_lower a hi
  have hb : 1 < -lorentz (n (v 0)) (n (v 1)) := by rw [hl]; exact axis_lower hp hab
  have hu : 0 ≤ L (n (v 0)) := by
    by_cases h : v 0 = z
    · rw [h]; exact le_of_eq ez.symm
    · exact (hs _ hx.1.symm hy.1.symm h).le
  have hv : 0 ≤ L (n (v 1)) := by
    by_cases h : v 1 = z
    · rw [h]; exact le_of_eq ez.symm
    · exact (hs _ hx.2.symm hy.2.symm h).le
  have hpos : 0 < L (n (v 0)) ∨ 0 < L (n (v 1)) := by
    by_cases h : v 0 = z
    · exact Or.inr (hs _ hx.2.symm hy.2.symm (fun e => hab.1 (h.trans e.symm)))
    · exact Or.inl (hs _ hx.1.symm hy.1.symm h)
  have H (w : V) (hw : away v w) (h0 : L (n w) = 0) :
      0 < (transverse L / rayOf (n w)).re :=
    transverse_pos align hb (by rw [hl]; exact X_ge hp hw.1.symm)
      (by rw [hl]; exact X_ge hp hw.2.symm) L hu hv hpos h0
  have h := H _ hx ex
  exact ⟨_, by intro he; simp [he] at h, h, H _ hy ey, fun hz => H _ hz ez⟩

theorem halfPlanes_of_concentric (hp : Representative D p) (hr : Concentric D t p R)
    (a : Pair) (hi : Inside D t a.1) :
    HalfPlanes D (axes t a) (transformed p R a) := by
  constructor
  · rintro x y hx hy ⟨z,hf⟩
    obtain ⟨r, hr', hu, hv, _⟩ := outer_direction hp hr a hi hx hy hf
    exact ⟨r,hr',hu,hv⟩
  · intro x y z hx hy hz hf
    obtain ⟨r, hr', hu, hv, hw⟩ := outer_direction hp hr a hi hx hy hf
    exact ⟨r,hr',hu,hv,hw hz⟩

theorem cochain_of_concentric (hp : Representative D p) (hr : Concentric D t p R)
    (a : Pair) (hi : Inside D t a.1) (hb : BoundaryInjection D (axes t a)) :
    Nonempty (Cochain D (axes t a) (transformed p R a)) :=
  cochain_of_halfPlanes hb (halfPlanes_of_concentric hp hr a hi)

theorem reference_of_concentric [DecidableEq V] {S : Shrink} {f : Split V} {l : List V}
    (hp : Representative D p) (hr : Concentric D t p R) (a : Pair)
    (hi : Inside D t a.1) (hb : BoundaryInjection D (axes t a))
    (hf : Refines D (axes t a) f [axes t a 2, axes t a 3] l) (hc : l.IsChain (rim D))
    (hm : Tracks S (traceAngle (transformed p R a) l)) :
    Nonempty (Reference D (axes t a) (transformed p R a) S) :=
  reference_of_halfPlanes hb (halfPlanes_of_concentric hp hr a hi) hf hc hm

end
end CFMP7.Winding

