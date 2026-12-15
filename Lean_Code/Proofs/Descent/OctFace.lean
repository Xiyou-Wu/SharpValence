import Lean_Code.Proofs.Descent.OctOpen

/-! R2 line 116. The original lateral faces correspond to the four
zero coordinates, the four truncation faces to coordinates equal to
one half. The eight signed triangular faces fill precisely the rim. -/
noncomputable section
namespace CFMPA.Oct.Opening
open CFMPA.Density CFMP7 CFMP7.Realization Set Real
open scoped Classical

def face (i : Idx) (cut : Bool) :=
  {y ∈ oct | wt y i = if cut then (1:ℝ)/2 else 0}

theorem face_tip (i : Idx) (cut : Bool) (u : Fin 6) :
    tip u ∈ face i cut ↔ (cut = true ↔ (Slot.endpoints u).1 = i ∨ (Slot.endpoints u).2 = i) := by
  simp only [face,mem_setOf_eq,tip_mem,true_and,weight_tip]
  split_ifs <;> norm_num <;> tauto

def sign (i : Idx) (cut : Bool) (k : Fin 3) : ℝ :=
  if (cut = true ↔ i = 0 ∨ i = k.succ) then 1 else -1

theorem plane (i : Idx) (cut : Bool) (y : Param) :
    wt y i = (if cut then (1:ℝ)/2 else 0) ↔ (∑ k, sign i cut k * y k) = 1 := by
  fin_cases i <;> cases cut <;>
    simp +decide [wt,point,inv,Matrix.cons_val_two,Fin.sum_univ_succ,sign] <;>
    constructor <;> intro h <;> linarith

def corner (i : Idx) (cut : Bool) (k : Fin 3) := axis k (sign i cut k)

theorem corner_ideal (i : Idx) (cut : Bool) (k : Fin 3) :
    prod (corner i cut k) (corner i cut k) = 1 := by
  simp [prod,corner,axis,Pi.single_apply,sign]
  split <;> norm_num

theorem face_triangle (i : Idx) (cut : Bool) (y : Param) :
    y ∈ face i cut ↔ ∃ a : Param, (∀ k, 0 ≤ a k) ∧ (∑ k, a k) = 1 ∧
      y = ∑ k, a k • corner i cut k := by
  have act (a : Param) (k : Fin 3) :
      (∑ j, a j • corner i cut j) k = a k * sign i cut k := by
    simp [corner,axis,Finset.sum_apply,Pi.single_apply]
  have sm (k : Fin 3) : |sign i cut k| = 1 := by unfold sign;split <;> simp
  rw [face,mem_setOf_eq,plane]
  constructor
  · rintro ⟨hy,h⟩
    have e (k) : 0 ≤ |y k| - sign i cut k * y k := sub_nonneg.mpr (by
      simpa only [abs_mul,sm,one_mul] using le_abs_self (sign i cut k * y k))
    have hr : (∑ k, (|y k| - sign i cut k * y k)) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun k _ => e k)
      rw [Finset.sum_sub_distrib,h,Fin.sum_univ_three]
      exact sub_nonpos.mpr hy
    refine ⟨fun k => sign i cut k * y k,fun k => ?_,h,?_⟩
    · exact le_of_le_of_eq (abs_nonneg (y k)) (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => e j)).mp hr _
        (Finset.mem_univ k)))
    funext k
    rw [act]
    unfold sign;split <;> ring
  rintro ⟨a,ha,hs,rfl⟩
  constructor
  · suffices (∑ k, |(∑ j, a j • corner i cut j) k|) ≤ 1 by rw [Fin.sum_univ_three] at this;exact this
    simp only [act,abs_mul,sm,mul_one,abs_of_nonneg (ha _),hs,le_refl]
  · refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro k _
    rw [act]
    unfold sign;split <;> ring

theorem face_count (i : Idx) (cut : Bool) :
    (Finset.univ.filter (fun u => tip u ∈ face i cut)).card = 3 := by
  have h : ∀ i : Idx, ∀ c : Bool, (Finset.univ.filter (fun u =>
      (c = true ↔ (Slot.endpoints u).1 = i ∨ (Slot.endpoints u).2 = i))).card = 3 := by decide
  rw [← h i cut]
  congr 1
  apply Finset.filter_congr
  exact fun u _ => face_tip i cut u

theorem face_union (y : Param) :
    (∃ i cut, y ∈ face i cut) ↔ |y 0| + |y 1| + |y 2| = 1 := by
  constructor
  · rintro ⟨i,c,hy⟩
    obtain ⟨a,ha,hs,rfl⟩ := (face_triangle i c y).mp hy
    have he (k : Fin 3) : |(∑ j, a j • corner i c j) k| = a k := by
      have sm : |sign i c k| = 1 := by unfold sign;split <;> simp
      simp [corner,axis,Finset.sum_apply,Pi.single_apply,abs_mul,sm,abs_of_nonneg (ha k)]
    rw [he,he,he,← Fin.sum_univ_three,hs]
  intro hy
  have hv : y ∈ oct := hy.le
  let s (k : Fin 3) := decide (0 ≤ y k)
  have ex : ∀ f : Fin 3 → Bool, ∃ i : Idx, ∃ b : Bool, ∀ k : Fin 3,
      (f k = true ↔ (b = true ↔ i = 0 ∨ i = k.succ)) := by decide
  obtain ⟨i,b,e⟩ := ex s
  refine ⟨i,b,hv,(plane _ _ _).mpr ?_⟩
  have hh (k) : sign i b k * y k = |y k| := by
    simp only [sign,← e,s,decide_eq_true_eq]
    split
    · next h => rw [one_mul,abs_of_nonneg h]
    · next h => rw [neg_one_mul,abs_of_neg (not_le.mp h)]
  simp only [hh,Fin.sum_univ_three,hy]

end CFMPA.Oct.Opening
