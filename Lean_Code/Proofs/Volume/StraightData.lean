import Lean_Code.Foundations.Descent.Tile

/-! Projective straightening allowing repeated walls. Mass above 1/2
can occur at just one label. Balance that mass, then move toward its
orthogonal projection. For mass above 2/3 first add a positive multiple
of the original point, so the single-label case also has a timelike sum. -/
noncomputable section
namespace CFMPA.Straight
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open scoped Classical

abbrev Cell := Piece Kernel.standard

def mix {I : Type} (n : I → V4) (L : Idx → I) (y : Vec) : V4 :=
  ∑ i, y i • n (L i)

variable {I : Type} {n : I → V4} (L : Idx → I)
  (f : Cell → wallRegion n) (x : Cell)

def mass (a : I) := ∑ i : Idx, if L i = a then x.val i else 0
def excess (p : ℝ) := max (2*p-1) 0
def capWeight := ∑ i, x.val i * max (3*mass L x (L i)-2) 0
def base : V4 := mix n L x.val + capWeight L x • (f x).val.val
def corr (a : I) :=
  let h := excess (mass L x a);
  -h + min 1 (3*h) * (h - lorentz (base L f x) (n a))
def weight : Vec := fun i =>
  x.val i * (1 + corr L f x (L i) / max (mass L x (L i)) (1/2))
def raw : V4 := mix n L (weight L f x) + capWeight L x • (f x).val.val

theorem mix_dot (y : Vec) (v : V4) : lorentz (mix n L y) v =
    ∑ i, y i * lorentz (n (L i)) v := by
  let g : V4 →ₗ[ℝ] ℝ := {
    toFun := fun u => lorentz u v
    map_add' := fun _ _ => lorentz_add _ _ _
    map_smul' := fun _ _ => lorentz_scale _ _ _ }
  exact (show g (mix n L y) = _ from by
    rw [mix,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl)

theorem mass_pair {a b : I} (hne : a ≠ b) : mass L x a + mass L x b ≤ 1 := by
  unfold mass
  rw [← Finset.sum_add_distrib,← x.property.total]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : L i = a
  · simp [h,hne]
  rw [if_neg h,zero_add]; split; exact le_rfl; exact x.property.nonneg i

theorem mass_upper (a : I) : mass L x a ≤ 1 := by
  unfold mass
  rw [← x.property.total]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact x.property.nonneg i

theorem mass_inj (h : Function.Injective L) (i : Idx) : mass L x (L i) = x.val i := by
  simp [mass,h.eq_iff]

theorem over_nonneg : 0 ≤ capWeight L x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (x.property.nonneg i) (le_max_right _ _)

theorem over_zero (h : ∀ a, mass L x a ≤ 2/3) : capWeight L x = 0 := by
  exact Finset.sum_eq_zero fun i _ => by
    rw [max_eq_right (by linarith [h (L i)] : 3*mass L x (L i)-2 ≤ 0),mul_zero]

theorem mass_witness {a : I} (ha : 0 < mass L x a) : ∃ i, L i = a ∧ 0 < x.val i := by
  by_contra! h
  exact ha.not_ge (Finset.sum_nonpos fun i _ => by split; exact h i ‹_›; exact le_rfl)

theorem over_pos {a : I} (ha : 2/3 < mass L x a) : 0 < capWeight L x := by
  obtain ⟨i,hi,hx⟩ := mass_witness L x (show 0 < mass L x a by linarith)
  refine lt_of_lt_of_le (b:=x.val i * max (3*mass L x (L i)-2) 0) ?_
    (Finset.single_le_sum (f:=fun i => x.val i * max (3*mass L x (L i)-2) 0)
      (fun j _ => mul_nonneg (x.property.nonneg j) (le_max_right _ _)) (Finset.mem_univ _))
  rw [hi]
  exact mul_pos hx (lt_max_of_lt_left (by linarith))

theorem corr_zero {a : I} (ha : mass L x a ≤ 1/2) : corr L f x a = 0 := by
  norm_num [corr,excess,max_eq_right (show 2*mass L x a-1 ≤ 0 by linarith)]

theorem raw_light (h : ∀ a, mass L x a ≤ 1/2) : raw L f x = base L f x := by
  have he : weight L f x = x.val := by ext i; simp [weight,corr_zero L f x (h _)]
  rw [raw,he,base]

theorem raw_heavy {a : I} (ha : 1/2 < mass L x a) :
    raw L f x = base L f x + corr L f x a • n a := by
  have he (i : Idx) : weight L f x i • n (L i) = x.val i • n (L i) +
      (if L i = a then x.val i else 0) • ((corr L f x a / mass L x a) • n a) := by
    by_cases h : L i = a
    · simp only [mul_one,↓reduceIte,weight,h,max_eq_left ha.le,mul_add,add_smul,mul_smul]
    have hb : mass L x (L i) ≤ 1/2 := by linarith [mass_pair L x h]
    simp [weight,h,corr_zero L f x hb]
  unfold raw base mix
  simp_rw [he,Finset.sum_add_distrib,← Finset.sum_smul]
  rw [← mass,smul_smul,mul_div_cancel₀ _ (show mass L x a ≠ 0 by linarith)]
  abel

end CFMPA.Straight
