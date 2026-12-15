import Lean_Code.Proofs.Descent.Marking
import Lean_Code.Foundations.Descent.WallDomain
import Mathlib.Topology.CompactOpen

/-! R2, lines 1848–1851. Normalized chords in a convex hyperbolic wall
region commute with Lorentz transformations. This gives a map-of-pairs
homotopy after passage to the quotient by the same deck action. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7.Spec CFMP7.Descent.Rigidity Topology
open scoped unitInterval

def chord (t : I) (x y : H) : V4 :=
  (1-t.val) • x.val + t.val • y.val

theorem chord_time (t : I) (x y : H) : 0 < chord t x y 0 := by
  change 0 < (1-t.val) * x.val 0 + t.val * y.val 0
  rcases t.property.1.eq_or_lt with h|h
  · rw [← h,sub_zero,one_mul,zero_mul,add_zero]
    exact x.property.2
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) x.property.2.le)
    (mul_pos h y.property.2)

theorem chord_norm (t : I) (x y : H) : lorentz (chord t x y) (chord t x y) < 0 := by
  unfold chord
  rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val (_+_),lorentz_swap y.val (_+_),
    lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_scale,lorentz_scale,
    lorentz_swap y.val x.val,x.property.1,y.property.1]
  nlinarith only [mul_le_mul_of_nonneg_left (product_one x y)
    (mul_nonneg (sub_nonneg.mpr t.property.2) t.property.1)]

def arc (t : I) (x y : H) : H :=
  ⟨CFMP7.Descent.Rigidity.normalize (chord t x y),by
    let u := chord t x y
    have hu : 0 < -lorentz u u := neg_pos.mpr (chord_norm t x y)
    constructor
    · change lorentz (CFMP7.Descent.Rigidity.normalize u) (CFMP7.Descent.Rigidity.normalize u) = -1
      unfold CFMP7.Descent.Rigidity.normalize
      rw [lorentz_scale, lorentz_swap u (_ • _), lorentz_scale, ← mul_assoc, ← pow_two,
        inv_pow, Real.sq_sqrt hu.le]
      rw [inv_neg,neg_mul,inv_mul_cancel₀ (chord_norm t x y).ne]
    · exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu)) (chord_time t x y)⟩

theorem arc_zero (x y : H) : arc 0 x y = x := by
  apply Subtype.ext
  change CFMP7.Descent.Rigidity.normalize (chord 0 x y) = x.val
  simp [CFMP7.Descent.Rigidity.normalize,chord,x.property.1]

theorem arc_one (x y : H) : arc 1 x y = y := by
  apply Subtype.ext
  change CFMP7.Descent.Rigidity.normalize (chord 1 x y) = y.val
  simp [CFMP7.Descent.Rigidity.normalize,chord,y.property.1]

theorem arc_eq (t : I) {x y x' y' : H} (A : V4 →ₗ[ℝ] V4)
    (ha : ∀ v, lorentz (A v) (A v) = lorentz v v)
    (hx : A x.val = x'.val) (hy : A y.val = y'.val) :
    A (arc t x y).val = (arc t x' y').val := by
  have he : A (chord t x y) = chord t x' y' := by simp [chord,hx,hy]
  change A (CFMP7.Descent.Rigidity.normalize (chord t x y)) = CFMP7.Descent.Rigidity.normalize (chord t x' y')
  rw [← he]
  simp only [CFMP7.Descent.Rigidity.normalize,map_smul,ha]

theorem arc_plane (t : I) {x y : H} {a : V4}
    (hx : x ∈ plane a) (hy : y ∈ plane a) : arc t x y ∈ plane a := by
  change lorentz x.val a = 0 at hx
  change lorentz y.val a = 0 at hy
  change lorentz (CFMP7.Descent.Rigidity.normalize (chord t x y)) a = 0
  simp only [CFMP7.Descent.Rigidity.normalize,lorentz_scale,chord,lorentz_add,hx,hy,mul_zero,add_zero]

variable {J : Type} {n : J → V4}

def wallArc (t : I) (x y : wallRegion n) : wallRegion n :=
  ⟨arc t x.val y.val,by
    intro i
    change lorentz (CFMP7.Descent.Rigidity.normalize (chord t x.val y.val)) (n i) ≤ 0
    rw [CFMP7.Descent.Rigidity.normalize,lorentz_scale]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [chord,lorentz_add,lorentz_scale,lorentz_scale]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) (x.property i))
      (mul_nonpos_of_nonneg_of_nonpos t.property.1 (y.property i))⟩

theorem continuous_wallArc {Z : Type*} [TopologicalSpace Z]
    {t : Z → I} {x y : Z → wallRegion n} (ht : Continuous t)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => wallArc (t z) (x z) (y z)) := by
  let v (z : Z) := chord (t z) (x z).val (y z).val
  have hv : Continuous v := by
    exact (continuous_const.sub ht.subtype_val).smul hx.subtype_val.subtype_val |>.add
      (ht.subtype_val.smul hy.subtype_val.subtype_val)
  have hl : Continuous (fun z => lorentz (v z) (v z)) := by unfold lorentz;fun_prop
  have hu : Continuous (fun z => CFMP7.Descent.Rigidity.normalize (v z)) :=
    (hl.neg.sqrt.inv₀ (fun z => (Real.sqrt_pos.mpr
      (neg_pos.mpr (chord_norm (t z) (x z).val (y z).val))).ne')).smul hv
  exact (hu.subtype_mk _).subtype_mk _

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Equivariance for the same action, in fibrewise form. No orientation
condition is imposed on the Lorentz transformations. -/
def CommonAction (q : Z → X) (p : wallRegion n → Y) (a b : Z → wallRegion n) : Prop :=
  ∀ z w, q z = q w → ∃ A : V4 →ₗ[ℝ] V4,
    (∀ v, lorentz (A v) (A v) = lorentz v v) ∧
    A (a z).val.val = (a w).val.val ∧ A (b z).val.val = (b w).val.val ∧
    ∀ x y : wallRegion n, A x.val.val = y.val.val → p x = p y

theorem homotopy_of_lifts (q : Z → X) (hq : IsQuotientMap q)
    (p : C(wallRegion n,Y)) (a b : C(Z,wallRegion n)) (h g : C(X,Y))
    (ha : ∀ z, p (a z) = h (q z)) (hb : ∀ z, p (b z) = g (q z))
    (action : CommonAction q p a b) (D : Set X) (B : Set Y)
    (planes : ∀ z, q z ∈ D → ∃ i, (a z).val ∈ plane (n i) ∧ (b z).val ∈ plane (n i))
    (boundary : ∀ i, ∀ u : wallRegion n, u.val ∈ plane (n i) → p u ∈ B) :
    Nonempty (h.HomotopyWith g (fun f => Set.MapsTo f D B)) := by
  let l (x : X) := Classical.choose (hq.surjective x)
  have hl (x) : q (l x) = x := Classical.choose_spec (hq.surjective x)
  let F (v : I × X) := p (wallArc v.1 (a (l v.2)) (b (l v.2)))
  have Fq (t : I) (z : Z) : F (t,q z) = p (wallArc t (a z) (b z)) := by
    obtain ⟨A,he,hu,hv,eq⟩ := action _ _ (hl (q z))
    exact eq _ _ (arc_eq t A he hu hv)
  have Fcont : Continuous F := by
    apply hq.continuous_lift_prod_right
    simp_rw [Fq]
    exact p.continuous.comp (continuous_wallArc continuous_fst
      (a.continuous.comp continuous_snd) (b.continuous.comp continuous_snd))
  have F0 (x) : F (0,x) = h x := by
    have H (u v : wallRegion n) : wallArc 0 u v = u := Subtype.ext (arc_zero _ _)
    simp only [F,H,ha,hl]
  have F1 (x) : F (1,x) = g x := by
    have H (u v : wallRegion n) : wallArc 1 u v = v := Subtype.ext (arc_one _ _)
    simp only [F,H,hb,hl]
  refine ⟨⟨⟨⟨F,Fcont⟩,F0,F1⟩,?_⟩⟩
  intro t x hx
  obtain ⟨i,hi,hj⟩ := planes (l x) (by rwa [hl])
  exact boundary i (wallArc t (a (l x)) (b (l x))) (arc_plane t hi hj)

/-- Topological and metric conclusion of the marking argument, under the
geometric lift and local-chart data of R2, lines 1848–1851. -/
theorem marked_isometry {M N : Type*} [MetricSpace M] [MetricSpace N]
    [CompactSpace M] [ConnectedSpace M]
    (q : Z → M) (hq : IsQuotientMap q)
    (p : C(wallRegion n,N)) (a b : C(Z,wallRegion n)) (h : M ≃ₜ N) (g : C(M,N))
    (ha : ∀ z, p (a z) = h (q z)) (hb : ∀ z, p (b z) = g (q z))
    (action : CommonAction q p a b) (D : Set M) (B : Set N)
    (planes : ∀ z, q z ∈ D → ∃ i, (a z).val ∈ plane (n i) ∧ (b z).val ∈ plane (n i))
    (boundary : ∀ i, ∀ u : wallRegion n, u.val ∈ plane (n i) → p u ∈ B)
    (loc : IsLocalHomeomorph g) (iso : LocallyIsometric g) (dx : Intrinsic M) (dy : Intrinsic N) :
    Nonempty ((⟨h,h.continuous⟩ : C(M,N)).HomotopyWith g (fun f => Set.MapsTo f D B)) ∧
    Function.Bijective g ∧ Isometry g := by
  obtain ⟨H⟩ := homotopy_of_lifts q hq p a b ⟨h,h.continuous⟩ g ha hb action D B planes boundary
  exact ⟨⟨H⟩,straightening h g loc iso H.toHomotopy dx dy⟩

end CFMPA.Descent.Marking
