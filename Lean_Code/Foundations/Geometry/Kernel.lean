import Lean_Code.Foundations.Geometry.Block

/-! Adapted from CFMP8.Kernel. Marked homeomorphisms to a fixed truncation. All arguments here
are projective and make no use of dihedral angles. -/
noncomputable section
namespace CFMP7.Kernel
open Realization

variable {A B C D : Gram} {x y : Vec} {i j : Idx}

def mass (x : Vec) : ℝ := ∑ i, x i
def excess (x : Vec) (i : Idx) : ℝ := 2*x i - mass x
def width (A : Gram) (x : Vec) (i : Idx) : ℝ := excess x i - row A x i
def raw (A B : Gram) (x : Vec) : Vec := fun i =>
  x i - max (excess x i) 0 + max (excess x i) 0 * (width B x i / width A x i)
def project (x : Vec) : Vec := scale (mass x)⁻¹ x
def changeBlock (A B : Gram) (x : Vec) := project (raw A B x)

theorem lowerTerm (A : Gram) (hx : ∀ i, 0 ≤ x i) (i j : Idx) :
    x j * A.g i j ≤ (if j = i then 2*x j else 0) - x j := by
  by_cases ne : j = i
  · subst j; rw [A.diag, if_pos rfl]; linarith
  rw [if_neg ne]
  linarith only [mul_le_mul_of_nonneg_left (A.off i j (Ne.symm ne)).le (hx j)]

theorem row_upper (A : Gram) (hx : ∀ i, 0 ≤ x i) (i : Idx) :
    row A x i ≤ excess x i := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => lowerTerm A hx i j)
  simpa [row, excess, mass, Finset.sum_sub_distrib] using hs

theorem width_pos (B : Gram) (hx : Block A x) (i : Idx) : 0 < width B x i := by
  obtain ⟨j, ne, pos⟩ := hx.another i
  have hs : row B x i < ∑ k, ((if k = i then 2*x k else 0) - x k) := by
    refine Finset.sum_lt_sum (fun k _ => lowerTerm B hx.nonneg i k)
      ⟨j,Finset.mem_univ _,?_⟩
    rw [if_neg (Ne.symm ne)]
    linarith only [mul_lt_mul_of_pos_left (B.off i j ne) pos]
  apply sub_pos.mpr
  simpa [excess, mass, Finset.sum_sub_distrib] using hs

theorem pair_le (hx : ∀ i, 0 ≤ x i) (ne : i ≠ j) : x i + x j ≤ mass x := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset Idx)) (f := x) (fun k _ _ => hx k)
  simpa [ne, mass] using hs

theorem other_small (hx : ∀ i, 0 ≤ x i) (hi : 0 < excess x i) (ne : j ≠ i) :
    excess x j ≤ 0 := by
  unfold excess at *
  linarith [pair_le hx ne]

theorem raw_fixed (A B : Gram) (hi : excess x i ≤ 0) : raw A B x i = x i := by
  simp [raw, max_eq_right hi]

theorem mass_change (eq : ∀ j, j ≠ i → y j = x j) :
    mass y - mass x = y i - x i := by
  unfold mass
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ ne => by simp [eq j ne])
    (by simp)]

theorem width_fixed (C : Gram) (eq : ∀ j, j ≠ i → y j = x j) :
    width C y i = width C x i := by
  have rs : row C y i - row C x i = y i - x i := by
    unfold row
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
      (fun j _ ne => by simp [eq j ne]) (by simp), C.diag]
    ring
  unfold width excess
  linarith only [mass_change eq, rs]

theorem raw_facts (B : Gram) (hx : Block A x) :
    let y := raw A B x
    (∀ i, 0 ≤ y i) ∧ 0 < mass y ∧ (∀ i, row B y i ≤ 0) ∧ raw B A y = x := by
  have ht : mass x = 1 := hx.total
  by_cases dom : ∃ i, 0 < excess x i
  · obtain ⟨i,hi⟩ := dom
    let y := raw A B x
    have eq (j) (ne : j ≠ i) : y j = x j :=
      raw_fixed A B (other_small hx.nonneg hi ne)
    have wa := width_pos A hx i
    have wb := width_pos B hx i
    have ww : 0 < width B x i / width A x i := div_pos wb wa
    have yi : y i = x i - excess x i + excess x i * (width B x i / width A x i) := by
      simp [y, raw, max_eq_left hi.le]
    have ye : excess y i = excess x i * (width B x i / width A x i) := by
      have hs := mass_change eq
      unfold excess at *
      linarith only [hs, yi]
    have yh : 0 < excess y i := ye.symm ▸ mul_pos hi ww
    have yp : 0 < y i := by
      have ub : x i ≤ mass x := Finset.single_le_sum (f := x)
        (fun k _ => hx.nonneg k) (Finset.mem_univ i)
      have s : 0 ≤ x i - excess x i := by unfold excess; linarith
      rw [yi]
      exact add_pos_of_nonneg_of_pos s (mul_pos hi ww)
    have yn (j) : 0 ≤ y j := by
      by_cases ji : j = i
      · subst j; exact yp.le
      rw [eq j ji]; exact hx.nonneg j
    have my : 0 < mass y := lt_of_lt_of_le yp
      (Finset.single_le_sum (f := y) (fun k _ => yn k) (Finset.mem_univ i))
    refine ⟨yn, my, ?_, ?_⟩
    · intro j
      by_cases ji : j = i
      · subst j
        have cut : excess x i ≤ width A x i := by unfold width; linarith [hx.cut i]
        have bnd := mul_le_mul_of_nonneg_right cut ww.le
        rw [mul_div_cancel₀ _ wa.ne'] at bnd
        have fixed := width_fixed B eq
        change row B y i ≤ 0
        change excess y i - row B y i = width B x i at fixed
        linarith only [ye, bnd, fixed]
      exact le_trans (row_upper B yn j) (other_small yn yh ji)
    · change raw B A y = x
      funext j
      by_cases ji : j = i
      · subst j
        unfold raw
        rw [max_eq_left yh.le, width_fixed A eq, width_fixed B eq, ye, yi]
        field_simp
        ring
      rw [raw_fixed B A (other_small yn yh ji), eq j ji]
  · push Not at dom
    have id (C D : Gram) : raw C D x = x := funext (fun i => raw_fixed C D (dom i))
    dsimp only
    rw [id, id]
    exact ⟨hx.nonneg, ht.symm ▸ one_pos, fun i => le_trans (row_upper B hx.nonneg i) (dom i),
      rfl⟩


theorem raw_scale (A B : Gram) (t : ℝ) (ht : 0 < t) (x : Vec) :
    raw A B (scale t x) = scale t (raw A B x) := by
  have m : mass (scale t x) = t * mass x := by simp [scale, mass, Finset.mul_sum]
  have ex (i) : excess (scale t x) i = t * excess x i := by
    rw [excess, m, excess]; unfold scale; ring
  have wd (C : Gram) (i) : width C (scale t x) i = t * width C x i := by
    rw [width, ex, row_scale, width]; ring
  funext i
  have mx : max (t * excess x i) 0 = t * max (excess x i) 0 := by
    rcases le_total (excess x i) 0 with l|l
    · rw [max_eq_right l, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht.le l), mul_zero]
    rw [max_eq_left l, max_eq_left (mul_nonneg ht.le l)]
  unfold raw
  rw [ex, wd, wd, mx, mul_div_mul_left _ _ ht.ne']
  unfold scale
  ring

theorem change_mem (B : Gram) (hx : Block A x) : Block B (changeBlock A B x) := by
  obtain ⟨yn,my,cut,_⟩ := raw_facts B hx
  unfold changeBlock project
  constructor
  · intro j
    exact mul_nonneg (inv_pos.mpr my).le (yn j)
  · simp only [scale, ← Finset.mul_sum]
    exact inv_mul_cancel₀ my.ne'
  · intro j
    rw [row_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr my).le (cut j)

theorem change_inverse (B : Gram) (hx : Block A x) :
    changeBlock B A (changeBlock A B x) = x := by
  obtain ⟨_,my,_,inv⟩ := raw_facts B hx
  unfold changeBlock project
  rw [raw_scale _ _ _ (inv_pos.mpr my), inv]
  funext k
  simp [scale, mass, ← Finset.mul_sum, hx.total]
  exact mul_inv_cancel_left₀ my.ne' (x k)

theorem continuous_raw (A B : Gram) :
    Continuous (fun p : Piece A => raw A B p.val) := by
  have cm : Continuous mass := by unfold mass; fun_prop
  have ce (i) : Continuous (fun x => excess x i) := by unfold excess; fun_prop
  have cw (C : Gram) (i) : Continuous (fun x => width C x i) := by
    exact (ce i).sub (by unfold row; fun_prop)
  apply continuous_pi
  intro i
  have p := ((ce i).comp (continuous_subtype_val (p := Block A))).max (continuous_const (y := 0))
  have w : Continuous (fun x : Piece A => width B x.val i / width A x.val i) :=
    ((cw B i).comp continuous_subtype_val).div ((cw A i).comp continuous_subtype_val)
      (fun x => (width_pos A x.property i).ne')
  exact (((continuous_apply i).comp continuous_subtype_val).sub p).add (p.mul w)

theorem continuous_change (A B : Gram) :
    Continuous (fun p : Piece A => (⟨changeBlock A B p.val, change_mem B p.property⟩ : Piece B)) := by
  have cm : Continuous mass := by unfold mass; fun_prop
  have cr := continuous_raw A B
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  exact ((cm.comp cr).inv₀ (fun p => (raw_facts B p.property).2.1.ne')).mul
    ((continuous_apply k).comp cr)

def blockHomeomorph (A B : Gram) : Piece A ≃ₜ Piece B where
  toFun p := ⟨changeBlock A B p.val, change_mem B p.property⟩
  invFun p := ⟨changeBlock B A p.val, change_mem A p.property⟩
  left_inv p := Subtype.ext (change_inverse B p.property)
  right_inv p := Subtype.ext (change_inverse A p.property)
  continuous_toFun := continuous_change A B
  continuous_invFun := continuous_change B A


variable {σ : Equiv.Perm Idx}

theorem mass_move (σ : Equiv.Perm Idx) (x : Vec) : mass (move σ x) = mass x := by
  unfold mass
  rw [← Equiv.sum_comp σ]
  simp

theorem raw_zero (B : Gram) (hx : Block A x) (hi : x i = 0) : raw A B x i = 0 := by
  have ex : excess x i ≤ 0 := by simp [excess, mass, hi, hx.total]
  rw [raw_fixed _ _ ex, hi]

theorem change_zero (B : Gram) (hx : Block A x) (hi : x i = 0) :
    changeBlock A B x i = 0 := by
  unfold changeBlock project scale
  rw [raw_zero B hx hi, mul_zero]

theorem raw_move (p : Matches A B i σ) (q : Matches C D i σ)
    (hx : Block A x) (hi : x i = 0) :
    raw B D (move σ x) = move σ (raw A C x) := by
  funext k
  obtain ⟨j,rfl⟩ := σ.surjective k
  rw [move_at]
  by_cases ji : j = i
  · subst j
    obtain ⟨hy,hj⟩ := p.maps_face hx hi
    rw [raw_zero D hy hj, raw_zero C hx hi]
  simp only [raw, width, excess, move_at, mass_move, p.row_move hi ji, q.row_move hi ji]

theorem change_move (p : Matches A B i σ) (q : Matches C D i σ)
    (hx : Block A x) (hi : x i = 0) :
    changeBlock B D (move σ x) = move σ (changeBlock A C x) := by
  unfold changeBlock project
  rw [raw_move p q hx hi, mass_move]
  rfl

variable {T : Type} {P : Pairing T} {G H : T → Gram}

def overall (G H : T → Gram) : Pieces G → Pieces H :=
  fun x => ⟨x.1, blockHomeomorph (G x.1) (H x.1) x.2⟩

theorem overall_continuous (G H : T → Gram) : Continuous (overall G H) := by
  apply continuous_sigma_iff.mpr
  intro t
  exact (@continuous_sigmaMk T (fun r => Piece (H r)) _ t).comp
    (blockHomeomorph (G t) (H t)).continuous

theorem overall_seam (p : Compatible P G) (q : Compatible P H)
    (x y : Pieces G) (seam : Seam p x y) :
    Quot.mk (Seam q) (overall G H x) = Quot.mk (Seam q) (overall G H y) := by
  cases seam with
  | face t i x =>
    let b : Face (H t) i := ⟨changeBlock (G t) (H t) x.val,
      change_mem (H t) x.property.1, change_zero (H t) x.property.1 x.property.2⟩
    apply (glued_pair q t i b).trans
    apply congrArg (Quot.mk (Seam q))
    apply congrArg (@Sigma.mk T (fun t => Piece (H t)) (P.mate t i))
    apply Subtype.ext
    exact (change_move (p t i) (q t i) x.property.1 x.property.2).symm

def quotientMap (p : Compatible P G) (q : Compatible P H) : Glued p → Glued q :=
  Quot.lift (fun x => Quot.mk (Seam q) (overall G H x)) (overall_seam p q)

theorem quotient_continuous (p : Compatible P G) (q : Compatible P H) :
    Continuous (quotientMap p q) :=
  continuous_quot_lift (overall_seam p q) (continuous_quot_mk.comp (overall_continuous G H))

theorem quotient_inverse (p : Compatible P G) (q : Compatible P H) :
    Function.LeftInverse (quotientMap q p) (quotientMap p q) := by
  intro x
  induction x using Quot.inductionOn with
  | h x =>
    obtain ⟨t,z⟩ := x
    change Quot.mk (Seam p) (overall H G (overall G H ⟨t,z⟩)) = Quot.mk (Seam p) ⟨t,z⟩
    apply congrArg (Quot.mk (Seam p))
    apply congrArg (@Sigma.mk T (fun s => Piece (G s)) t)
    apply Subtype.ext
    exact change_inverse (H t) z.property

def gluedHomeomorph (p : Compatible P G) (q : Compatible P H) : Glued p ≃ₜ Glued q where
  toFun := quotientMap p q
  invFun := quotientMap q p
  left_inv := quotient_inverse p q
  right_inv := quotient_inverse q p
  continuous_toFun := quotient_continuous p q
  continuous_invFun := quotient_continuous q p


theorem change_cut (B : Gram) (hx : Block A x) (hi : row A x i = 0) :
    row B (changeBlock A B x) i = 0 := by
  have wa : width A x i = excess x i := by simp [width, hi]
  have ep : 0 < excess x i := wa ▸ width_pos A hx i
  let y := raw A B x
  have eq (j) (ne : j ≠ i) : y j = x j :=
    raw_fixed A B (other_small hx.nonneg ep ne)
  have yi : y i = x i - excess x i + width B x i := by
    change raw A B x i = _
    unfold raw
    rw [max_eq_left ep.le, wa, mul_div_cancel₀ _ ep.ne']
  have fixed := width_fixed B eq
  change excess y i - row B y i = width B x i at fixed
  have cut : row B y i = 0 := by
    unfold excess at *
    linarith only [fixed, mass_change eq, yi]
  unfold changeBlock project
  rw [row_scale, cut, mul_zero]

theorem change_cut_iff (B : Gram) (hx : Block A x) :
    row B (changeBlock A B x) i = 0 ↔ row A x i = 0 := by
  refine ⟨fun h => ?_, change_cut B hx⟩
  have back := change_cut A (change_mem B hx) h
  rwa [change_inverse _ hx] at back

theorem change_zero_iff (B : Gram) (hx : Block A x) :
    changeBlock A B x i = 0 ↔ x i = 0 := by
  refine ⟨fun h => ?_, change_zero B hx⟩
  have back := change_zero A (change_mem B hx) h
  rwa [change_inverse _ hx] at back

/- The fixed affine truncation removes the four open caps xᵢ > 2/3.
   The matrix and its matching proof are independent of all edge data. -/
def standard : Gram where
  g i j := if i = j then 1 else -2
  diag i := by simp
  symm i j := by
    by_cases h : i = j
    · subst j; rfl
    rw [if_neg h, if_neg (Ne.symm h)]
  off i j ne := by rw [if_neg ne]; norm_num

theorem standard_row (x : Vec) (i : Idx) : row standard x i = 3*x i - 2*mass x := by
  calc
    _ = ∑ j, ((if j = i then 3*x j else 0) - 2*x j) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases ki : k = i
      · subst k; rw [Gram.diag, if_pos rfl]; ring
      simp [standard, ki, Ne.symm ki]
      ring
    _ = _ := by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, mass]

theorem standard_block (x : Vec) : Block standard x ↔
    (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, x i ≤ 2/3 := by
  constructor
  · intro hx
    refine ⟨hx.nonneg, hx.total, fun i => ?_⟩
    have h := hx.cut i
    rw [standard_row, show mass x = 1 from hx.total] at h
    linarith
  · rintro ⟨nn,ht,b⟩
    refine ⟨nn, ht, fun i => ?_⟩
    rw [standard_row, show mass x = 1 from ht]
    linarith [b i]

theorem standard_compatible (P : Pairing T) :
    Compatible P (fun _ => standard) := by
  intro t i j k _ _
  simp [standard]

abbrev FixedCore (P : Pairing T) := Glued (standard_compatible P)

def fixedCoreHomeomorph (p : Compatible P G) : Glued p ≃ₜ FixedCore P :=
  gluedHomeomorph p (standard_compatible P)

theorem fixedCore_marked (p : Compatible P G) (x : Pieces G) :
    fixedCoreHomeomorph p (Quot.mk (Seam p) x) =
      Quot.mk (Seam (standard_compatible P)) (overall G (fun _ => standard) x) := rfl


end CFMP7.Kernel

