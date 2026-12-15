import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Lean_Code.Foundations.Geometry.Gram

/-! R1 §6. Adapted from CFMP8.Realization. Barycentric coordinates in the basis of four polar normals.
The entries encode negative edge coshes off the diagonal. The projective
lemmas require no upper bound on the edge lengths. -/
noncomputable section
namespace CFMP7.Realization

abbrev Idx := Fin 4
abbrev Vec := Idx → ℝ

structure Gram where
  g : Idx → Idx → ℝ
  diag : ∀ i, g i i = 1
  symm : ∀ i j, g i j = g j i
  off : ∀ i j, i ≠ j → g i j < -1

def row (A : Gram) (x : Vec) (i : Idx) : ℝ := ∑ j, x j * A.g i j
def form (A : Gram) (x y : Vec) : ℝ := ∑ i, x i * row A y i

structure Block (A : Gram) (x : Vec) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  total : ∑ i, x i = 1
  cut : ∀ i, row A x i ≤ 0

variable {A B : Gram} {x y : Vec} {i j : Idx}

theorem Block.another (hx : Block A x) (i : Idx) : ∃ j, i ≠ j ∧ 0 < x j := by
  by_contra! h
  have zero : ∀ j, j ≠ i → x j = 0 := fun j ne =>
    le_antisymm (h j (Ne.symm ne)) (hx.nonneg j)
  have hi : x i = 1 := by
    have ht := hx.total
    rw [Finset.sum_eq_single i (fun j _ ne => zero j ne) (by simp)] at ht
    exact ht
  have hc := hx.cut i
  unfold row at hc
  rw [Finset.sum_eq_single i (fun j _ ne => by simp [zero j ne]) (by simp),
      A.diag, hi] at hc
  norm_num at hc

theorem Block.strictRow (hx : Block A x) (i : Idx) :
    row A x i < 2 * x i - 1 := by
  obtain ⟨j, ne, pos⟩ := hx.another i
  calc
    row A x i < ∑ k, ((if k = i then 2 * x k else 0) - x k) := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases eq : k = i
        · subst k
          rw [if_pos rfl, A.diag]
          linarith
        · rw [if_neg eq]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (hx.nonneg k)
            (show A.g i k + 1 ≤ 0 by linarith [A.off i k (Ne.symm eq)])]
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        rw [if_neg (Ne.symm ne)]
        nlinarith [mul_lt_mul_of_pos_left (A.off i j ne) pos]
    _ = _ := by rw [Finset.sum_sub_distrib, hx.total]; simp

theorem disjoint_cuts (hx : Block A x) (ne : i ≠ j)
    (hi : row A x i = 0) (hj : row A x j = 0) : False := by
  have h : x i + x j ≤ 1 := by
    have s := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset Idx)) (f := x)
      (fun k _ _ => hx.nonneg k)
    simpa [ne, hx.total] using s
  linarith [hx.strictRow i, hx.strictRow j]

theorem timelike (hx : Block A x) : form A x x < 0 := by
  obtain ⟨i, -, pi⟩ := hx.another 0
  obtain ⟨j, ne, pj⟩ := hx.another i
  have neg : ∃ k, x k * row A x k < 0 := by
    rcases (hx.cut i).lt_or_eq with li | ei
    · exact ⟨i, mul_neg_of_pos_of_neg pi li⟩
    · have lj := lt_of_le_of_ne (hx.cut j) (fun ej => disjoint_cuts hx ne ei ej)
      exact ⟨j, mul_neg_of_pos_of_neg pj lj⟩
  obtain ⟨k, hk⟩ := neg
  exact Finset.sum_neg' (fun t _ => mul_nonpos_of_nonneg_of_nonpos (hx.nonneg t) (hx.cut t))
    ⟨k, Finset.mem_univ _, hk⟩


def scale (t : ℝ) (x : Vec) : Vec := fun i => t * x i

theorem row_scale (t : ℝ) : row A (scale t x) i = t * row A x i := by
  simp [scale, row, mul_assoc, Finset.mul_sum]

theorem form_scale (t u : ℝ) :
    form A (scale t x) (scale u y) = (t * u) * form A x y := by
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [row_scale]
  unfold scale
  ring

def normalize (A : Gram) (x : Vec) : Vec :=
  scale (Real.sqrt (-form A x x))⁻¹ x

theorem normalized_unit (hx : Block A x) :
    form A (normalize A x) (normalize A x) = -1 := by
  have hp := neg_pos.mpr (timelike hx)
  have nz := (timelike hx).ne
  unfold normalize
  rw [form_scale, ← mul_inv, ← pow_two, Real.sq_sqrt hp.le]
  field_simp

def edge (A : Gram) (i j : Idx) : ℝ := -A.g i j
theorem edge_gt_one (A : Gram) (ne : i ≠ j) : 1 < edge A i j := by
  unfold edge
  linarith [A.off i j ne]
theorem edge_swap (A : Gram) (i j : Idx) : edge A j i = edge A i j :=
  congrArg Neg.neg (A.symm j i)

def ray (A : Gram) (i j : Idx) : Vec :=
  fun k => (if k = i then edge A i j else 0) + (if k = j then 1 else 0)

theorem ray_row (k : Idx) :
    row A (ray A i j) k = edge A i j * A.g k i + A.g k j := by
  simp [row, ray, add_mul, ite_mul, Finset.sum_add_distrib]

theorem ray_form (y : Vec) :
    form A (ray A i j) y = edge A i j * row A y i + row A y j := by
  simp [form, ray, add_mul, ite_mul, Finset.sum_add_distrib]

theorem ray_orthogonal (A : Gram) (i j : Idx) : row A (ray A i j) i = 0 := by
  rw [ray_row, A.diag]; simp [edge]

theorem ray_other (A : Gram) (i j : Idx) :
    row A (ray A i j) j = 1 - edge A i j ^ 2 := by
  rw [ray_row, A.diag, A.symm j i]
  unfold edge
  ring

theorem ray_square (A : Gram) (i j : Idx) :
    form A (ray A i j) (ray A i j) = 1 - edge A i j ^ 2 := by
  rw [ray_form, ray_orthogonal, ray_other, mul_zero, zero_add]

def corner (A : Gram) (i j : Idx) : Vec :=
  scale (edge A i j + 1)⁻¹ (ray A i j)

theorem corner_mem (A : Gram) (ne : i ≠ j) :
    Block A (corner A i j) ∧ row A (corner A i j) i = 0 := by
  have e := edge_gt_one A ne
  have hp : 0 < edge A i j + 1 := by linarith
  have ep : 0 < edge A i j := by linarith
  constructor
  · constructor
    · intro k
      unfold corner scale ray
      split_ifs <;> positivity
    · simp [corner, scale, ray, ← Finset.mul_sum, Finset.sum_add_distrib, hp.ne']
    · intro k
      unfold corner
      rw [row_scale]
      apply mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le
      by_cases ki : k = i
      · subst k; rw [ray_orthogonal]
      by_cases kj : k = j
      · subst k; rw [ray_other]; nlinarith
      rw [ray_row]
      apply add_nonpos
      · exact mul_nonpos_of_nonneg_of_nonpos ep.le (by linarith [A.off k i ki])
      · linarith [A.off k j kj]
  · unfold corner
    rw [row_scale, ray_orthogonal, mul_zero]

def endpoint (A : Gram) (i j : Idx) : Vec := normalize A (ray A i j)

theorem endpoint_data (A : Gram) (ne : i ≠ j) :
    form A (endpoint A i j) (endpoint A i j) = -1 ∧
    row A (endpoint A i j) i = 0 ∧
    form A (endpoint A i j) (endpoint A j i) = -edge A i j := by
  have e := edge_gt_one A ne
  have hp : 0 < -(1 - edge A i j ^ 2) := by nlinarith
  have nz : 1 - edge A i j ^ 2 ≠ 0 := by linarith
  unfold endpoint normalize
  rw [form_scale, form_scale, ray_square, ray_square, edge_swap A i j,
      ← mul_inv, ← pow_two, Real.sq_sqrt hp.le, row_scale, ray_orthogonal, mul_zero,
      ray_form, ray_other, ray_orthogonal, edge_swap A i j]
  refine ⟨?_, rfl, ?_⟩ <;> field_simp
  ring


/- The fourth coordinate of a point in the side opposite i vanishes.
   The permutation σ is the labelled face pairing extended to the omitted vertex. -/
def move (σ : Equiv.Perm Idx) (x : Vec) : Vec := fun k => x (σ.symm k)

@[simp] theorem move_at (σ : Equiv.Perm Idx) (x : Vec) (i : Idx) :
    move σ x (σ i) = x i := by simp [move]

def Matches (A B : Gram) (i : Idx) (σ : Equiv.Perm Idx) : Prop :=
  ∀ k l, k ≠ i → l ≠ i → B.g (σ k) (σ l) = A.g k l

variable {σ : Equiv.Perm Idx}

theorem Matches.reverse (h : Matches A B i σ) : Matches B A (σ i) σ.symm := by
  intro k l ki li
  have hk : σ.symm k ≠ i := fun e => ki (σ.symm_apply_eq.mp e)
  have hl : σ.symm l ≠ i := fun e => li (σ.symm_apply_eq.mp e)
  simpa using (h _ _ hk hl).symm

theorem Matches.row_move (h : Matches A B i σ) (hx : x i = 0) (ne : j ≠ i) :
    row B (move σ x) (σ j) = row A x j := by
  unfold row
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro k _
  rw [move_at]
  by_cases ki : k = i
  · simp [ki, hx]
  · rw [h _ _ ne ki]

theorem Matches.form_move (h : Matches A B i σ) (hx : x i = 0) (hy : y i = 0) :
    form B (move σ x) (move σ y) = form A x y := by
  unfold form
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro k _
  rw [move_at]
  by_cases ki : k = i
  · simp [ki, hx]
  · rw [h.row_move hy ki]

theorem Matches.maps_face (h : Matches A B i σ) (hb : Block A x) (hx : x i = 0) :
    Block B (move σ x) ∧ move σ x (σ i) = 0 := by
  refine ⟨⟨fun k => hb.nonneg (σ.symm k), ?_, ?_⟩, by simpa using hx⟩
  · rw [← Equiv.sum_comp σ]
    simpa using hb.total
  · intro j
    obtain ⟨k, rfl⟩ := σ.surjective j
    by_cases ki : k = i
    · subst k
      unfold row
      apply Finset.sum_nonpos
      intro l _
      by_cases eq : l = σ i
      · simp [eq, hx]
      apply mul_nonpos_of_nonneg_of_nonpos (hb.nonneg (σ.symm l))
      linarith [B.off _ _ (Ne.symm eq)]
    · rw [h.row_move hx ki]
      exact hb.cut k

def Face (A : Gram) (i : Idx) := {x : Vec // Block A x ∧ x i = 0}

def Matches.faceEquiv (h : Matches A B i σ) : Face A i ≃ Face B (σ i) where
  toFun x := ⟨move σ x.val, h.maps_face x.property.1 x.property.2⟩
  invFun y := ⟨move σ.symm y.val, by
    simpa using h.reverse.maps_face y.property.1 y.property.2⟩
  left_inv x := by apply Subtype.ext; funext k; simp [move]
  right_inv y := by apply Subtype.ext; funext k; simp [move]

def distCosh (A : Gram) (x y : Vec) : ℝ :=
  -form A (normalize A x) (normalize A y)

theorem face_distCosh (h : Matches A B i σ) (x y : Face A i) :
    distCosh B (h.faceEquiv x).val (h.faceEquiv y).val = distCosh A x.val y.val := by
  change distCosh B (move σ x.val) (move σ y.val) = _
  unfold distCosh normalize
  rw [form_scale, form_scale, h.form_move x.property.2 x.property.2,
      h.form_move y.property.2 y.property.2, h.form_move x.property.2 y.property.2]


theorem normalize_scale (t : ℝ) (ht : 0 < t) (A : Gram) (x : Vec) :
    normalize A (scale t x) = normalize A x := by
  unfold normalize
  rw [form_scale, ← mul_neg, ← pow_two, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le]
  funext k
  simp only [scale, mul_inv]
  field_simp

theorem edge_length (A : Gram) (ne : i ≠ j) :
    distCosh A (corner A i j) (corner A j i) = edge A i j := by
  have h : 0 < (edge A i j + 1)⁻¹ := inv_pos.mpr (by linarith [edge_gt_one A ne])
  have h' : 0 < (edge A j i + 1)⁻¹ := by rwa [edge_swap A i j]
  unfold distCosh corner
  rw [normalize_scale _ h, normalize_scale _ h']
  exact neg_eq_iff_eq_neg.mpr (endpoint_data A ne).2.2

theorem Matches.move_corner (h : Matches A B i σ) {l : Idx} (ki : j ≠ i) (li : l ≠ i) :
    move σ (corner A j l) = corner B (σ j) (σ l) := by
  funext k
  obtain ⟨r, rfl⟩ := σ.surjective k
  rw [move_at]
  simp [corner, scale, ray, edge, h _ _ ki li]

theorem compact_block (A : Gram) : IsCompact {x : Vec | Block A x} := by
  have hc : IsClosed {x : Vec | Block A x} := by
    have sets : {x : Vec | Block A x} =
        (⋂ i, {x : Vec | 0 ≤ x i}) ∩ {x : Vec | ∑ i, x i = 1} ∩
          (⋂ i, {x : Vec | row A x i ≤ 0}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨⟨h.nonneg, h.total⟩, h.cut⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [sets]
    refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i)) ?_) (isClosed_iInter fun i => ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · unfold row
      exact isClosed_le (by fun_prop) continuous_const
  apply (isCompact_Icc (a := (0 : Vec)) (b := (1 : Vec))).of_isClosed_subset hc
  intro x hx
  change Block A x at hx
  refine ⟨hx.nonneg, fun i => ?_⟩
  have h := Finset.single_le_sum (f := x) (fun k _ => hx.nonneg k) (Finset.mem_univ i)
  rw [hx.total] at h
  exact h

abbrev Piece (A : Gram) := {x : Vec // Block A x}

instance pieceCompact (A : Gram) : CompactSpace (Piece A) :=
  isCompact_iff_compactSpace.mp (compact_block A)

theorem compact_normalized (A : Gram) :
    IsCompact (normalize A '' {x : Vec | Block A x}) := by
  apply (compact_block A).image_of_continuousOn
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hf : Continuous (fun x => form A x x) := by
    unfold form row
    fun_prop
  have hz : Real.sqrt (-form A x x) ≠ 0 :=
    (Real.sqrt_pos.mpr (neg_pos.mpr (timelike hx))).ne'
  exact continuousAt_pi.mpr fun k =>
    ((hf.continuousAt.neg.sqrt.inv₀ hz).mul (continuous_apply k).continuousAt)


/- A pairing may identify two different sides of one labelled tetrahedron.
   The gluing relation only identifies points on the paired side. -/
structure Pairing (T : Type) where
  mate : T → Idx → T
  label : T → Idx → Equiv.Perm Idx
  reverse : ∀ t i, mate (mate t i) (label t i i) = t
  invLabel : ∀ t i, label (mate t i) (label t i i) = (label t i).symm
  free : ∀ t i, mate t i ≠ t ∨ label t i i ≠ i

variable {T : Type} {P : Pairing T} {G : T → Gram}

def Compatible (P : Pairing T) (G : T → Gram) : Prop :=
  ∀ t i, Matches (G t) (G (P.mate t i)) i (P.label t i)

theorem compatible_of_common_edges
    (h : ∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
      edge (G t) j k = edge (G (P.mate t i)) (P.label t i j) (P.label t i k)) :
    Compatible P G := by
  intro t i j k ji ki
  by_cases eq : j = k
  · subst k
    rw [Gram.diag, Gram.diag]
  · exact neg_injective (h t i j k ji ki eq).symm

abbrev Pieces (G : T → Gram) := Σ t, Piece (G t)

def sidePoint (t : T) (i : Idx) (x : Face (G t) i) : Pieces G :=
  ⟨t, x.val, x.property.1⟩

inductive Seam (h : Compatible P G) : Pieces G → Pieces G → Prop where
  | face (t : T) (i : Idx) (x : Face (G t) i) :
    Seam h (sidePoint t i x)
      (sidePoint (P.mate t i) (P.label t i i) ((h t i).faceEquiv x))

abbrev Glued (h : Compatible P G) := Quot (Seam h)

theorem glued_pair (h : Compatible P G) (t : T) (i : Idx) (x : Face (G t) i) :
    Quot.mk (Seam h) (sidePoint t i x) =
      Quot.mk (Seam h) (sidePoint (P.mate t i) (P.label t i i)
        ((h t i).faceEquiv x)) := Quot.sound (.face t i x)

theorem glued_compact [Finite T] (h : Compatible P G) : CompactSpace (Glued h) := by
  haveI : CompactSpace (Pieces G) := by
    constructor
    have cover : (Set.univ : Set (Pieces G)) =
        ⋃ t, Set.range (fun x : Piece (G t) => (⟨t,x⟩ : Pieces G)) := by
      ext z
      obtain ⟨t,x⟩ := z
      exact ⟨fun _ => Set.mem_iUnion.mpr ⟨t, x, rfl⟩, fun _ => Set.mem_univ _⟩
    rw [cover]
    exact isCompact_iUnion fun t =>
      isCompact_range (@continuous_sigmaMk T (fun r => Piece (G r)) _ t)
  exact Quot.compactSpace


theorem form_symm (A : Gram) (x y : Vec) : form A x y = form A y x := by
  unfold form row
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [A.symm l k]
  ring

theorem row_sub (A : Gram) (x y : Vec) (i : Idx) :
    row A (x-y) i = row A x i - row A y i := by
  simp [row, sub_mul, Finset.sum_sub_distrib]

theorem form_difference (A : Gram) (x y : Vec) :
    form A (x-y) (x-y) = form A x x + form A y y - 2*form A x y := by
  calc
    _ = form A x x + form A y y - form A x y - form A y x := by
      unfold form
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [row_sub, Pi.sub_apply]
      ring
    _ = _ := by rw [form_symm A y x]; ring

theorem distCosh_self (hx : Block A x) : distCosh A x x = 1 := by
  rw [distCosh, normalized_unit hx, neg_neg]

open CFMP7.Gram

theorem matrix_entries (A : Gram) :
    A.g = fun i j => matrix (edge A 0 1) (edge A 0 2) (edge A 0 3)
      (edge A 1 2) (edge A 1 3) (edge A 2 3) i j := by
  funext k l
  fin_cases k <;> fin_cases l <;> simp [matrix, edge, A.diag, A.symm]
  all_goals exact A.symm _ _

/- The common-length input is indexed by ordered vertex pairs. Only unequal
   indices are queried. No assumption of injectivity between pairs is used. -/
variable {E : Type} (P : Pairing T)

structure EdgeMap (P : Pairing T) (E : Type) where
  read : T → Idx → Idx → E
  symm : ∀ t i j, read t i j = read t j i
  across : ∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
    read t j k = read (P.mate t i) (P.label t i j) (P.label t i k)

variable {P} (r : EdgeMap P E) (X : E → ℝ) (hp : ∀ e, 1 < X e)

def gramOf (r : EdgeMap P E) (X : E → ℝ) (hp : ∀ e, 1 < X e) (t : T) : Gram where
  g i j := if i = j then 1 else -X (r.read t i j)
  diag i := by simp
  symm i j := by
    by_cases ne : i = j
    · subst j; rfl
    · rw [if_neg ne, if_neg (Ne.symm ne), r.symm t i j]
  off i j ne := by rw [if_neg ne]; exact neg_lt_neg (hp _)

theorem edge_gramOf (t : T) (ne : i ≠ j) :
    edge (gramOf r X hp t) i j = X (r.read t i j) := by
  simp [edge, gramOf, ne]

theorem gramOf_compatible : Compatible P (gramOf r X hp) := by
  apply compatible_of_common_edges
  intro t i j k ji ki ne
  rw [edge_gramOf _ _ _ _ ne, edge_gramOf _ _ _ _ ((P.label t i).injective.ne ne),
      r.across t i j k ji ki ne]

theorem common_length (t : T) (ne : i ≠ j) :
    let B := gramOf r X hp t
    distCosh B (corner B i j) (corner B j i) = X (r.read t i j) :=
  (edge_length _ ne).trans (edge_gramOf r X hp t ne)

theorem compact_common_quotient [Finite T] :
    CompactSpace (Glued (gramOf_compatible r X hp)) :=
  glued_compact _



/-- The open ordinary region in the fixed order 01, 02, 03, 12, 13, 23. -/
def Ordinary (A : Gram) : Prop :=
  0 < delta (edge A 0 1) (edge A 0 2) (edge A 0 3) (edge A 1 2) (edge A 1 3) (edge A 2 3)

end CFMP7.Realization
